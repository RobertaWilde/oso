//! Static analysis for Polar policies.
//!
//! This module implements a conservative, syntax-aware analyzer for Polar rules. It reports rules
//! whose conjunction of conditions is provably impossible and `or` branches that cannot lead to a
//! successful rule evaluation.
//!
//! The analyzer only reports contradictions that can be established from parsed syntax and
//! constant constraints. Calls to application code, unregistered classes, dynamic fields, and
//! other unresolved operations are treated as potentially satisfiable. This keeps false positives
//! low for ordinary authorization policies.

#![allow(clippy::result_large_err)]

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};
use std::ops::{Add as _, Div as _, Mul as _, Rem as _, Sub as _};

use serde::Serialize;

use crate::error::PolarError;
use crate::kb::KnowledgeBase;
use crate::lexer::loc_to_pos;
use crate::numerics::Numeric;
use crate::parser::{parse_lines, Line};
use crate::rules::Rule;
use crate::sources::{Context, Source, SourceInfo};
use crate::terms::{
    has_rest_var, Call, Dictionary, Operation, Operator, Pattern, Symbol, Term, Value,
};

pub const UNSATISFIABLE_RULE_CODE: &str = "POLAR-STATIC-UNSATISFIABLE-RULE";
pub const UNREACHABLE_BRANCH_CODE: &str = "POLAR-STATIC-UNREACHABLE-BRANCH";
pub const PARSE_ERROR_CODE: &str = "POLAR-STATIC-PARSE-ERROR";

/// The kind of static-analysis finding.
#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum IssueKind {
    /// An entire rule has no satisfiable path.
    UnsatisfiableRule,
    /// One alternative of an `or` expression is impossible in the surrounding rule context.
    UnreachableBranch,
    /// The policy could not be parsed, so analysis is incomplete for that source.
    ParseError,
}

/// Severity used by reports and command-line consumers.
#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Severity {
    Error,
    Warning,
}

/// A source range with human-readable position and an optional rendered source excerpt.
#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct SourceSpan {
    pub file: Option<String>,
    pub line: usize,
    pub column: usize,
    pub end_line: usize,
    pub end_column: usize,
    pub offset: usize,
    pub end_offset: usize,
    pub snippet: Option<String>,
}

/// One piece of evidence supporting an explanation.
#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct Evidence {
    pub message: String,
    pub expression: Option<String>,
    pub span: Option<SourceSpan>,
}

/// A structured static-analysis finding.
#[derive(Debug, Clone, Serialize)]
pub struct AnalysisIssue {
    pub id: String,
    pub code: String,
    pub kind: IssueKind,
    pub severity: Severity,
    pub rule_name: String,
    /// Short English diagnostic suitable for editor diagnostics and machine matching.
    pub message: String,
    /// Stable machine-readable reason identifier.
    pub reason_code: String,
    /// Detailed, human-readable causal explanation.
    pub explanation: String,
    pub suggestion: Option<String>,
    pub span: Option<SourceSpan>,
    pub rule_span: Option<SourceSpan>,
    pub evidence: Vec<Evidence>,
    pub confidence: &'static str,
}

/// Aggregate counts in an [`AnalysisReport`].
#[derive(Debug, Clone, Default, Serialize)]
pub struct AnalysisSummary {
    pub sources: usize,
    pub rules: usize,
    pub issues: usize,
    pub unsatisfiable_rules: usize,
    pub unreachable_branches: usize,
    pub parse_errors: usize,
}

/// The complete result of analyzing one or more Polar sources or rules.
#[derive(Debug, Clone, Default, Serialize)]
pub struct AnalysisReport {
    pub summary: AnalysisSummary,
    pub issues: Vec<AnalysisIssue>,
}

impl AnalysisReport {
    /// Returns `true` when the report contains any finding.
    pub fn has_issues(&self) -> bool {
        !self.issues.is_empty()
    }

    /// Backwards-friendly alias for [`AnalysisReport::issues`].
    pub fn findings(&self) -> &[AnalysisIssue] {
        &self.issues
    }

    /// Backwards-friendly alias for [`AnalysisReport::issues`].
    pub fn diagnostics(&self) -> &[AnalysisIssue] {
        &self.issues
    }

    /// Returns all unsatisfiable-rule findings.
    pub fn unsatisfiable_rules(&self) -> impl Iterator<Item = &AnalysisIssue> {
        self.issues
            .iter()
            .filter(|issue| issue.kind == IssueKind::UnsatisfiableRule)
    }

    /// Returns all unreachable-branch findings.
    pub fn unreachable_branches(&self) -> impl Iterator<Item = &AnalysisIssue> {
        self.issues
            .iter()
            .filter(|issue| issue.kind == IssueKind::UnreachableBranch)
    }

    /// Serializes the report as pretty JSON.
    pub fn to_json(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string_pretty(self)
    }

    /// Renders a concise, explainable text report.
    pub fn render_text(&self) -> String {
        let mut output = String::new();
        for issue in &self.issues {
            let _ = writeln!(output, "[{}] {} ({})", issue.code, issue.message, issue.id);
            if let Some(span) = &issue.span {
                let file = span.file.as_deref().unwrap_or("<anonymous>");
                let _ = writeln!(output, "  location: {}:{}:{}", file, span.line, span.column);
                if let Some(snippet) = &span.snippet {
                    for line in snippet.lines() {
                        let _ = writeln!(output, "  {}", line);
                    }
                }
            }
            let _ = writeln!(output, "  reason: {}", issue.explanation);
            for evidence in &issue.evidence {
                if let Some(expression) = &evidence.expression {
                    let _ = writeln!(output, "  evidence: {} ({})", expression, evidence.message);
                }
            }
            if let Some(suggestion) = &issue.suggestion {
                let _ = writeln!(output, "  suggestion: {}", suggestion);
            }
            output.push('\n');
        }
        let summary = &self.summary;
        let _ = writeln!(
            output,
            "Analyzed {} source(s) and {} rule(s): {} issue(s), {} unsatisfiable rule(s), {} unreachable branch(es), {} parse error(s).",
            summary.sources,
            summary.rules,
            summary.issues,
            summary.unsatisfiable_rules,
            summary.unreachable_branches,
            summary.parse_errors
        );
        output
    }
}

/// Analyzes parsed Polar sources. Parse failures are represented as findings rather than returned
/// as `Err`, so callers always receive a report for the sources they supplied.
pub fn analyze_sources(sources: Vec<Source>) -> AnalysisReport {
    let source_count = sources.len();
    let mut parse_issues = Vec::new();
    let mut rules = Vec::new();

    for source in sources {
        match parse_lines(source) {
            Ok(lines) => {
                for line in lines {
                    if let Line::Rule(rule) = line {
                        rules.push(rule);
                    }
                }
            }
            Err(error) => parse_issues.push(parse_error_issue(&error)),
        }
    }

    let mut issues = analyze_rules(&rules).issues;
    issues.extend(parse_issues);
    finalize_report(issues, source_count, rules.len())
}

/// Analyzes a slice of already-parsed rules.
pub fn analyze_rules(rules: &[Rule]) -> AnalysisReport {
    let issues = analyze_rule_set(rules);
    finalize_report(issues, 0, rules.len())
}

/// Analyzes all rules currently stored in a [`KnowledgeBase`].
pub fn analyze_kb(kb: &KnowledgeBase) -> AnalysisReport {
    let rules: Vec<Rule> = kb
        .get_rules()
        .values()
        .flat_map(|generic_rule| generic_rule.rules.values())
        .map(|rule| (**rule).clone())
        .collect();
    analyze_rules(&rules)
}

/// Convenience wrapper for analyzing a single Polar source string.
pub fn analyze_str(source: &str) -> AnalysisReport {
    analyze_sources(vec![Source::new(source)])
}

/// Alias for [`analyze_sources`] for a concise public entry point.
pub fn analyze(sources: Vec<Source>) -> AnalysisReport {
    analyze_sources(sources)
}

fn parse_error_issue(error: &PolarError) -> AnalysisIssue {
    let span = error
        .get_context()
        .map(|context| span_from_context(&context));
    AnalysisIssue {
        id: String::new(),
        code: PARSE_ERROR_CODE.to_string(),
        kind: IssueKind::ParseError,
        severity: Severity::Error,
        rule_name: "<source>".to_string(),
        message: format!("Polar parse error: {}", error),
        reason_code: "parse_error".to_string(),
        explanation: "Polar 语法解析失败；分析器无法在不完整 AST 上可靠检查不可满足规则。"
            .to_string(),
        suggestion: Some("先修复报告中的语法错误，再重新运行静态分析。".to_string()),
        span,
        rule_span: None,
        evidence: vec![],
        confidence: "proven",
    }
}

fn finalize_report(mut issues: Vec<AnalysisIssue>, sources: usize, rules: usize) -> AnalysisReport {
    issues.sort_by(|left, right| {
        let left_span = left.span.as_ref();
        let right_span = right.span.as_ref();
        let left_key = (
            left_span
                .and_then(|span| span.file.clone())
                .unwrap_or_default(),
            left_span.map(|span| span.line).unwrap_or(usize::MAX),
            left_span.map(|span| span.column).unwrap_or(usize::MAX),
        );
        let right_key = (
            right_span
                .and_then(|span| span.file.clone())
                .unwrap_or_default(),
            right_span.map(|span| span.line).unwrap_or(usize::MAX),
            right_span.map(|span| span.column).unwrap_or(usize::MAX),
        );
        left_key
            .cmp(&right_key)
            .then_with(|| left.code.cmp(&right.code))
            .then_with(|| left.rule_name.cmp(&right.rule_name))
    });

    let mut summary = AnalysisSummary {
        sources,
        rules,
        ..AnalysisSummary::default()
    };
    for (index, issue) in issues.iter_mut().enumerate() {
        issue.id = format!("POLAR-STATIC-{:04}", index + 1);
        summary.issues += 1;
        match issue.kind {
            IssueKind::UnsatisfiableRule => summary.unsatisfiable_rules += 1,
            IssueKind::UnreachableBranch => summary.unreachable_branches += 1,
            IssueKind::ParseError => summary.parse_errors += 1,
        }
    }

    AnalysisReport { summary, issues }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ChoiceId {
    or_id: u64,
    branch_index: usize,
}

#[derive(Clone, Debug)]
struct BranchChoice {
    id: ChoiceId,
    branch_term: Term,
    index: usize,
}

#[derive(Clone, Debug)]
struct TaggedAtom {
    term: Term,
    scopes: Vec<ChoiceId>,
}

#[derive(Clone, Debug, Default)]
struct DnfPath {
    atoms: Vec<TaggedAtom>,
    choices: Vec<BranchChoice>,
}

#[derive(Clone, Debug)]
struct PathEvaluation {
    path: DnfPath,
    conflict: Option<Conflict>,
}

#[derive(Clone, Debug)]
struct RuleEvaluation {
    root_unsat: bool,
    paths: Vec<PathEvaluation>,
    branches: BTreeMap<ChoiceId, BranchChoice>,
}

#[derive(Clone, Debug)]
struct Conflict {
    reason_code: &'static str,
    summary: String,
    explanation: String,
    related: Vec<usize>,
    primary_span: Option<SourceSpan>,
    evidence: Vec<Evidence>,
}

impl Conflict {
    fn new(
        reason_code: &'static str,
        summary: impl Into<String>,
        explanation: impl Into<String>,
        related: Vec<usize>,
        primary_atom: &Term,
        evidence: Vec<Evidence>,
    ) -> Self {
        Self {
            reason_code,
            summary: summary.into(),
            explanation: explanation.into(),
            related,
            primary_span: span_of_term(primary_atom),
            evidence,
        }
    }
}

fn analyze_rule_set(rules: &[Rule]) -> Vec<AnalysisIssue> {
    let mut unsat_calls: BTreeSet<(String, usize)> = BTreeSet::new();
    let mut evaluations = Vec::new();

    for _ in 0..=rules.len().max(1) {
        evaluations = rules
            .iter()
            .map(|rule| RuleEvaluation::evaluate(rule, &unsat_calls))
            .collect();

        let mut clauses_by_key: BTreeMap<(String, usize), Vec<bool>> = BTreeMap::new();
        for (rule, evaluation) in rules.iter().zip(evaluations.iter()) {
            let key = (rule.name.0.clone(), rule.params.len());
            clauses_by_key
                .entry(key)
                .or_default()
                .push(evaluation.root_unsat);
        }

        let next_unsat_calls: BTreeSet<(String, usize)> = clauses_by_key
            .into_iter()
            .filter_map(|(key, clauses)| clauses.into_iter().all(|unsat| unsat).then_some(key))
            .collect();

        if next_unsat_calls == unsat_calls {
            break;
        }
        unsat_calls = next_unsat_calls;
    }

    let mut issues = Vec::new();
    for (rule, evaluation) in rules.iter().zip(evaluations) {
        issues.extend(evaluation.into_issues(rule));
    }
    issues
}

impl RuleEvaluation {
    fn evaluate(rule: &Rule, unsat_calls: &BTreeSet<(String, usize)>) -> Self {
        let head_atoms = head_constraints(rule);
        let mut or_id = 0_u64;
        let mut paths = dnf_expand(&rule.body, &[], &mut or_id);

        for path in &mut paths {
            let mut atoms = head_atoms.clone();
            atoms.append(&mut path.atoms);
            path.atoms = atoms;
        }

        let mut branches = BTreeMap::new();
        let mut evaluated_paths = Vec::with_capacity(paths.len());
        for path in paths {
            for choice in &path.choices {
                branches.insert(choice.id.clone(), choice.clone());
            }
            let conflict = Solver::default()
                .with_unsat_calls(unsat_calls)
                .solve(&path.atoms);
            evaluated_paths.push(PathEvaluation { path, conflict });
        }

        let root_unsat = !evaluated_paths.is_empty()
            && evaluated_paths.iter().all(|path| path.conflict.is_some());

        Self {
            root_unsat,
            paths: evaluated_paths,
            branches,
        }
    }

    fn into_issues(self, rule: &Rule) -> Vec<AnalysisIssue> {
        let mut issues = Vec::new();
        let rule_span = span_of_rule(rule);
        let rule_name = rule.name.0.clone();

        if self.root_unsat {
            if let Some(conflict) = self.paths.iter().find_map(|path| path.conflict.clone()) {
                issues.push(build_rule_issue(&rule_name, rule_span.clone(), conflict));
            }
        }

        for choice in self.branches.values() {
            let containing: Vec<&PathEvaluation> = self
                .paths
                .iter()
                .filter(|path| {
                    path.path
                        .choices
                        .iter()
                        .any(|candidate| candidate.id == choice.id)
                })
                .collect();

            if containing.is_empty() || containing.iter().any(|path| path.conflict.is_none()) {
                continue;
            }

            let attributed_to_branch = containing.iter().any(|path| {
                let Some(conflict) = &path.conflict else {
                    return false;
                };
                conflict.related.iter().any(|index| {
                    path.path
                        .atoms
                        .get(*index)
                        .is_some_and(|atom| atom.scopes.contains(&choice.id))
                })
            });
            if !attributed_to_branch {
                continue;
            }

            if let Some(conflict) = containing.iter().find_map(|path| path.conflict.clone()) {
                issues.push(build_branch_issue(
                    &rule_name,
                    rule_span.clone(),
                    choice,
                    conflict,
                ));
            }
        }

        issues
    }
}

fn build_rule_issue(
    rule_name: &str,
    rule_span: Option<SourceSpan>,
    conflict: Conflict,
) -> AnalysisIssue {
    AnalysisIssue {
        id: String::new(),
        code: UNSATISFIABLE_RULE_CODE.to_string(),
        kind: IssueKind::UnsatisfiableRule,
        severity: Severity::Error,
        rule_name: rule_name.to_string(),
        message: format!("Rule `{}` is unsatisfiable: {}.", rule_name, conflict.summary),
        reason_code: conflict.reason_code.to_string(),
        explanation: format!(
            "规则 `{}` 的所有可能执行路径都被静态约束证明为不可能：{}",
            rule_name, conflict.explanation
        ),
        suggestion: Some(
            "检查同一规则中互斥的常量、相等性、数值区间、成员关系或类型约束；删除或修正永不成立的条件。"
                .to_string(),
        ),
        span: conflict.primary_span,
        rule_span,
        evidence: conflict.evidence,
        confidence: "proven",
    }
}

fn build_branch_issue(
    rule_name: &str,
    rule_span: Option<SourceSpan>,
    choice: &BranchChoice,
    conflict: Conflict,
) -> AnalysisIssue {
    let branch_expression = choice.branch_term.to_string();
    let mut evidence = conflict.evidence;
    evidence.push(Evidence {
        message: "This `or` alternative is the branch that cannot satisfy the rule.".to_string(),
        expression: Some(branch_expression.clone()),
        span: span_of_term(&choice.branch_term),
    });

    AnalysisIssue {
        id: String::new(),
        code: UNREACHABLE_BRANCH_CODE.to_string(),
        kind: IssueKind::UnreachableBranch,
        severity: Severity::Error,
        rule_name: rule_name.to_string(),
        message: format!(
            "Unreachable `or` branch {} in rule `{}`: {}.",
            choice.index + 1,
            rule_name,
            conflict.summary
        ),
        reason_code: conflict.reason_code.to_string(),
        explanation: format!(
            "规则 `{}` 的第 {} 个 `or` 分支 `{}` 与规则内约束矛盾，在任何输入下都不会命中；{}",
            rule_name,
            choice.index + 1,
            branch_expression,
            conflict.explanation
        ),
        suggestion: Some("删除该死分支，或修正使其与其他条件冲突的常量/边界。".to_string()),
        span: span_of_term(&choice.branch_term).or(conflict.primary_span),
        rule_span,
        evidence,
        confidence: "proven",
    }
}

fn head_constraints(rule: &Rule) -> Vec<TaggedAtom> {
    let mut atoms = Vec::new();
    for parameter in &rule.params {
        let Some(specializer) = &parameter.specializer else {
            continue;
        };

        match specializer.value() {
            Value::Pattern(Pattern::Instance(instance)) => {
                if primitive_type_tag(&instance.tag.0).is_some() {
                    atoms.push(tagged(
                        Term::from(Value::Expression(Operation {
                            operator: Operator::Isa,
                            args: vec![parameter.parameter.clone(), specializer.clone()],
                        })),
                        Vec::new(),
                    ));
                }
                add_pattern_field_constraints(&mut atoms, &parameter.parameter, &instance.fields);
            }
            Value::Pattern(Pattern::Dictionary(dictionary)) => {
                add_pattern_field_constraints(&mut atoms, &parameter.parameter, dictionary);
            }
            _ => {
                atoms.push(tagged(
                    Term::from(Value::Expression(Operation {
                        operator: Operator::Unify,
                        args: vec![parameter.parameter.clone(), specializer.clone()],
                    })),
                    Vec::new(),
                ));
            }
        }
    }
    atoms
}

fn add_pattern_field_constraints(
    atoms: &mut Vec<TaggedAtom>,
    parameter: &Term,
    fields: &Dictionary,
) {
    for (field_name, field_value) in &fields.fields {
        let dot = Term::from(Value::Expression(Operation {
            operator: Operator::Dot,
            args: vec![
                parameter.clone(),
                Term::from(Value::String(field_name.0.clone())),
            ],
        }));
        atoms.push(tagged(
            Term::from(Value::Expression(Operation {
                operator: Operator::Unify,
                args: vec![dot, field_value.clone()],
            })),
            Vec::new(),
        ));
    }
}

fn tagged(term: Term, scopes: Vec<ChoiceId>) -> TaggedAtom {
    TaggedAtom { term, scopes }
}

/// Expands a formula into disjunctive normal form while retaining provenance for each `or`
/// alternative.
fn dnf_expand(term: &Term, scopes: &[ChoiceId], or_id: &mut u64) -> Vec<DnfPath> {
    if let Value::Expression(operation) = term.value() {
        match operation.operator {
            Operator::And => {
                let mut paths = vec![DnfPath::default()];
                for argument in &operation.args {
                    let child_paths = dnf_expand(argument, scopes, or_id);
                    paths = combine_paths(paths, child_paths);
                }
                return paths;
            }
            Operator::Or => {
                let current_or_id = *or_id;
                *or_id += 1;
                let mut paths = Vec::new();
                for (branch_index, branch) in operation.args.iter().enumerate() {
                    let choice_id = ChoiceId {
                        or_id: current_or_id,
                        branch_index,
                    };
                    let mut branch_scopes = scopes.to_vec();
                    branch_scopes.push(choice_id.clone());
                    let child_paths = dnf_expand(branch, &branch_scopes, or_id);
                    for mut path in child_paths {
                        path.choices.push(BranchChoice {
                            id: choice_id.clone(),
                            branch_term: branch.clone(),
                            index: branch_index,
                        });
                        paths.push(path);
                    }
                }
                return paths;
            }
            _ => {}
        }
    }

    vec![DnfPath {
        atoms: vec![tagged(term.clone(), scopes.to_vec())],
        choices: Vec::new(),
    }]
}

fn combine_paths(left: Vec<DnfPath>, right: Vec<DnfPath>) -> Vec<DnfPath> {
    let mut combined = Vec::with_capacity(left.len().saturating_mul(right.len()));
    for left_path in left {
        for right_path in &right {
            let mut path = left_path.clone();
            path.atoms.extend(right_path.atoms.clone());
            path.choices.extend(right_path.choices.clone());
            combined.push(path);
        }
    }
    combined
}

#[derive(Clone, Debug, PartialEq)]
enum Lit {
    Number(Numeric),
    String(String),
    Boolean(bool),
    List(Vec<Lit>),
    Dictionary(BTreeMap<String, Lit>),
}

impl fmt::Display for Lit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Lit::Number(number) => write!(f, "{}", number),
            Lit::String(value) => write!(f, "\"{}\"", value.replace('"', "\\\"")),
            Lit::Boolean(value) => write!(f, "{}", value),
            Lit::List(values) => {
                write!(f, "[")?;
                for (index, value) in values.iter().enumerate() {
                    if index > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", value)?;
                }
                write!(f, "]")
            }
            Lit::Dictionary(fields) => {
                write!(f, "{{")?;
                for (index, (key, value)) in fields.iter().enumerate() {
                    if index > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}: {}", key, value)?;
                }
                write!(f, "}}")
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum RefKey {
    Variable(String),
    Field { base: Box<RefKey>, field: String },
}

#[derive(Clone, Debug)]
struct Bound {
    value: Numeric,
    inclusive: bool,
    atom_index: usize,
}

#[derive(Clone, Debug, Default)]
struct Solver {
    bindings: BTreeMap<String, Term>,
    binding_origins: BTreeMap<String, usize>,
    exact: BTreeMap<RefKey, (Lit, usize)>,
    negatives: BTreeMap<RefKey, Vec<(Lit, usize)>>,
    lower: BTreeMap<RefKey, Bound>,
    upper: BTreeMap<RefKey, Bound>,
    allowed: BTreeMap<RefKey, (Vec<Lit>, usize)>,
    types: BTreeMap<RefKey, (String, usize)>,
    unsat_calls: BTreeSet<(String, usize)>,
}

impl Solver {
    fn with_unsat_calls(mut self, calls: &BTreeSet<(String, usize)>) -> Self {
        self.unsat_calls = calls.clone();
        self
    }

    fn solve(mut self, atoms: &[TaggedAtom]) -> Option<Conflict> {
        for (index, atom) in atoms.iter().enumerate() {
            if let Value::Expression(operation) = atom.term.value() {
                if matches!(operation.operator, Operator::Unify | Operator::Assign) {
                    if let Err(conflict) = self.process_unify_atom(&atom.term, index) {
                        return Some(conflict);
                    }
                }
            }
        }

        for (index, atom) in atoms.iter().enumerate() {
            if let Err(conflict) = self.process_atom(&atom.term, index) {
                return Some(conflict);
            }
        }
        None
    }

    fn resolve(&self, term: &Term) -> Term {
        self.resolve_depth(term, 0)
    }

    fn resolve_depth(&self, term: &Term, depth: u8) -> Term {
        if depth > 32 {
            return term.clone();
        }
        match term.value() {
            Value::Variable(symbol) if symbol.0 != "_" => {
                if let Some(bound) = self.bindings.get(&symbol.0) {
                    self.resolve_depth(bound, depth + 1)
                } else {
                    term.clone()
                }
            }
            Value::Expression(operation) => term.clone_with_value(Value::Expression(Operation {
                operator: operation.operator,
                args: operation
                    .args
                    .iter()
                    .map(|argument| self.resolve_depth(argument, depth + 1))
                    .collect(),
            })),
            Value::List(values) => term.clone_with_value(Value::List(
                values
                    .iter()
                    .map(|value| self.resolve_depth(value, depth + 1))
                    .collect(),
            )),
            Value::Dictionary(dictionary) => {
                let fields = dictionary
                    .fields
                    .iter()
                    .map(|(key, value)| (key.clone(), self.resolve_depth(value, depth + 1)))
                    .collect();
                term.clone_with_value(Value::Dictionary(Dictionary { fields }))
            }
            Value::Call(call) => term.clone_with_value(Value::Call(Call {
                name: call.name.clone(),
                args: call
                    .args
                    .iter()
                    .map(|argument| self.resolve_depth(argument, depth + 1))
                    .collect(),
                kwargs: call.kwargs.as_ref().map(|kwargs| {
                    kwargs
                        .iter()
                        .map(|(key, value)| (key.clone(), self.resolve_depth(value, depth + 1)))
                        .collect::<BTreeMap<_, _>>()
                }),
            })),
            _ => term.clone(),
        }
    }

    fn process_atom(&mut self, atom: &Term, index: usize) -> Result<(), Conflict> {
        if let Some(false) = eval_ground_bool(atom) {
            return Err(Conflict::new(
                "always_false_condition",
                format!("`{}` is always false", atom),
                format!(
                    "条件 `{}` 是常量表达式且求值为 false，因此该规则/分支不可能成功。",
                    atom
                ),
                vec![index],
                atom,
                vec![atom_evidence(
                    atom,
                    "Constant condition evaluates to false.",
                )],
            ));
        }

        if let Value::Call(call) = atom.value() {
            let call_key = (call.name.0.clone(), call.args.len());
            if self.unsat_calls.contains(&call_key) {
                return Err(Conflict::new(
                    "unsatisfiable_call",
                    format!(
                        "call `{}` targets a rule whose every clause is unsatisfiable",
                        call
                    ),
                    format!(
                        "调用 `{}` 指向的规则的所有子句都已被证明不可满足，因此当前路径也不可能成功。",
                        call
                    ),
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Called rule is proven unsatisfiable.")],
                ));
            }
            return Ok(());
        }

        let Some(operation) = atom.as_expression().ok() else {
            if matches!(atom.value(), Value::Boolean(false)) {
                return Err(Conflict::new(
                    "always_false_condition",
                    "`false` cannot be satisfied",
                    "字面量 `false` 作为条件永远不会成功。",
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Literal false.")],
                ));
            }
            return Ok(());
        };

        match operation.operator {
            Operator::Unify | Operator::Eq | Operator::Assign => {
                self.process_equality(operation, index, atom)
            }
            Operator::Neq => self.process_neq(operation, index, atom),
            Operator::Lt | Operator::Gt | Operator::Leq | Operator::Geq => {
                self.process_order(operation, index, atom)
            }
            Operator::In => self.process_in(operation, index, atom),
            Operator::Isa => self.process_isa(operation, index, atom),
            Operator::Not => self.process_not(operation, index, atom),
            _ => Ok(()),
        }
    }

    fn process_unify_atom(&mut self, atom: &Term, index: usize) -> Result<(), Conflict> {
        let operation = atom.as_expression().map_err(|_| {
            conflict_message("unexpected", "unexpected unification atom", atom, index)
        })?;
        if let Err(mut conflict) =
            self.unify_terms(&operation.args[0], &operation.args[1], 0, vec![index])
        {
            if operation.args.len() == 2 {
                for side in &operation.args {
                    if let Value::Variable(symbol) = side.value() {
                        if let Some(origin) = self.binding_origins.get(&symbol.0).copied() {
                            if !conflict.related.contains(&origin) {
                                conflict.related.push(origin);
                            }
                        }
                        conflict.summary = format!(
                            "variable `{}` has conflicting bindings: {}",
                            symbol.0, conflict.summary
                        );
                        conflict.explanation = format!(
                            "变量 `{}` 在同一路径中被统一到互斥的值；{}",
                            symbol.0, conflict.explanation
                        );
                        break;
                    }
                }
            }
            return Err(conflict);
        }
        Ok(())
    }

    fn process_equality(
        &mut self,
        operation: &Operation,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if operation.args.len() != 2 {
            return Ok(());
        }
        self.unify_terms(&operation.args[0], &operation.args[1], 0, vec![index])?;

        let left = self.resolve(&operation.args[0]);
        let right = self.resolve(&operation.args[1]);
        let (reference, literal) = match (reference_key(&left), literal_of(&right)) {
            (Some(key), Some(value)) => (key, value),
            (Some(key), None) => match (reference_key(&right), literal_of(&left)) {
                (None, Some(value)) => (key, value),
                _ => return Ok(()),
            },
            (None, _) => match (reference_key(&right), literal_of(&left)) {
                (Some(key), Some(value)) => (key, value),
                _ => return Ok(()),
            },
        };
        self.add_exact(reference, literal, index, atom)
    }

    fn process_neq(
        &mut self,
        operation: &Operation,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if operation.args.len() != 2 {
            return Ok(());
        }
        let left = self.resolve(&operation.args[0]);
        let right = self.resolve(&operation.args[1]);

        if let (Some(left_value), Some(right_value)) = (literal_of(&left), literal_of(&right)) {
            if compare_literals(Operator::Neq, &left_value, &right_value) == Some(false) {
                return Err(Conflict::new(
                    "ground_inequality_false",
                    format!("`{} != {}` is always false", left_value, right_value),
                    format!(
                        "在当前绑定下，`{}` 与 `{}` 相等，因此该 `!=` 条件为假。",
                        left_value, right_value
                    ),
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Resolved inequality is false.")],
                ));
            }
            return Ok(());
        }

        if let (Some(left_key), Some(right_key)) = (reference_key(&left), reference_key(&right)) {
            if left_key == right_key {
                return Err(Conflict::new(
                    "self_inequality",
                    format!("`{} != {}` compares the same reference", left, right),
                    format!(
                        "条件 `{}` 要求同一个值不等于自身，这在 Polar 中永远不成立。",
                        atom
                    ),
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Both operands are the same reference.")],
                ));
            }
            return Ok(());
        }

        let (key, value) = match (reference_key(&left), literal_of(&right)) {
            (Some(key), Some(value)) => (key, value),
            _ => match (reference_key(&right), literal_of(&left)) {
                (Some(key), Some(value)) => (key, value),
                _ => return Ok(()),
            },
        };
        self.add_negative(key, value, index, atom)
    }

    fn process_order(
        &mut self,
        operation: &Operation,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if operation.args.len() != 2 {
            return Ok(());
        }
        let left = self.resolve(&operation.args[0]);
        let right = self.resolve(&operation.args[1]);

        if let (Some(left_lit), Some(right_lit)) = (literal_of(&left), literal_of(&right)) {
            if compare_literals(operation.operator, &left_lit, &right_lit) == Some(false) {
                return Err(Conflict::new(
                    "ground_comparison_false",
                    format!("`{}` evaluates to false", atom),
                    format!("常量比较 `{}` 按 Polar 数值/字符串语义为假。", atom),
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Ground comparison is false.")],
                ));
            }
            return Ok(());
        }

        let (key, value, reference_on_left) = match (reference_key(&left), literal_of(&right)) {
            (Some(key), Some(Lit::Number(value))) => (key, value, true),
            _ => match (reference_key(&right), literal_of(&left)) {
                (Some(key), Some(Lit::Number(value))) => (key, value, false),
                _ => return Ok(()),
            },
        };

        let bound = if reference_on_left {
            match operation.operator {
                Operator::Gt => Bound {
                    value,
                    inclusive: false,
                    atom_index: index,
                },
                Operator::Geq => Bound {
                    value,
                    inclusive: true,
                    atom_index: index,
                },
                Operator::Lt => Bound {
                    value,
                    inclusive: false,
                    atom_index: index,
                },
                Operator::Leq => Bound {
                    value,
                    inclusive: true,
                    atom_index: index,
                },
                _ => return Ok(()),
            }
        } else {
            // `constant <op> reference` is the symmetric orientation.
            match operation.operator {
                Operator::Lt => Bound {
                    value,
                    inclusive: false,
                    atom_index: index,
                },
                Operator::Leq => Bound {
                    value,
                    inclusive: true,
                    atom_index: index,
                },
                Operator::Gt => Bound {
                    value,
                    inclusive: false,
                    atom_index: index,
                },
                Operator::Geq => Bound {
                    value,
                    inclusive: true,
                    atom_index: index,
                },
                _ => return Ok(()),
            }
        };

        let is_lower = if reference_on_left {
            matches!(operation.operator, Operator::Gt | Operator::Geq)
        } else {
            matches!(operation.operator, Operator::Lt | Operator::Leq)
        };
        self.add_bound(key, bound, is_lower, index, atom)
    }

    fn process_in(
        &mut self,
        operation: &Operation,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if operation.args.len() != 2 {
            return Ok(());
        }
        let left = self.resolve(&operation.args[0]);
        let right = self.resolve(&operation.args[1]);

        if let Some(right_values) = literal_of(&right).and_then(|value| match value {
            Lit::List(values) => Some(values),
            _ => None,
        }) {
            if right_values.is_empty() {
                return Err(Conflict::new(
                    "empty_membership",
                    format!("`{}` membership list is empty", atom),
                    format!(
                        "条件 `{}` 使用空列表进行成员判断；Polar 中 `x in []` 永远为假。",
                        atom
                    ),
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Empty membership list.")],
                ));
            }

            if let (Some(key), None) = (reference_key(&left), literal_of(&left)) {
                self.add_allowed(key, right_values, index, atom)?;
            } else if let Some(left_value) = literal_of(&left) {
                if !right_values.contains(&left_value) {
                    return Err(Conflict::new(
                        "membership_mismatch",
                        format!("`{}` is not in the supplied list", left_value),
                        format!(
                            "常量 `{}` 不在列表 `[{}]` 中。",
                            left_value,
                            right_values
                                .iter()
                                .map(Lit::to_string)
                                .collect::<Vec<_>>()
                                .join(", ")
                        ),
                        vec![index],
                        atom,
                        vec![atom_evidence(atom, "Ground membership check fails.")],
                    ));
                }
            }
        }
        Ok(())
    }

    fn process_isa(
        &mut self,
        operation: &Operation,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if operation.args.len() != 2 {
            return Ok(());
        }
        let left = self.resolve(&operation.args[0]);
        let right = self.resolve(&operation.args[1]);
        let Some(tag) = pattern_tag(&right) else {
            return Ok(());
        };
        let Some(canonical_tag) = primitive_type_tag(&tag) else {
            return Ok(());
        };

        if let Some(value) = literal_of(&left) {
            if primitive_type_name(&value) != Some(canonical_tag) {
                return Err(Conflict::new(
                    "type_mismatch",
                    format!("`{}` is not a {}", value, canonical_tag),
                    format!(
                        "常量 `{}` 的类型是 {}，与类型约束 `{}` 矛盾。",
                        value,
                        primitive_type_name(&value).unwrap_or("unknown"),
                        canonical_tag
                    ),
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Primitive type check fails.")],
                ));
            }
            return Ok(());
        }

        let Some(key) = reference_key(&left) else {
            return Ok(());
        };
        self.add_type(key, canonical_tag.to_string(), index, atom)
    }

    fn process_not(
        &mut self,
        operation: &Operation,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if operation.args.len() != 1 {
            return Ok(());
        }
        let inner = &operation.args[0];
        if eval_ground_bool(inner) == Some(true) {
            return Err(Conflict::new(
                "negated_always_true",
                format!(
                    "`not {}` is impossible because its inner condition is always true",
                    inner
                ),
                format!(
                    "`not {}` 否定的条件是常量永真条件，因此整个 `not` 条件永远为假。",
                    inner
                ),
                vec![index],
                atom,
                vec![atom_evidence(atom, "Negated condition is provably true.")],
            ));
        }

        if let Value::Expression(inner_operation) = inner.value() {
            if matches!(inner_operation.operator, Operator::Unify | Operator::Eq)
                && inner_operation.args.len() == 2
                && self.resolve(&inner_operation.args[0]) == self.resolve(&inner_operation.args[1])
            {
                return Err(Conflict::new(
                    "negated_self_equality",
                    "`not x = x` is impossible",
                    format!(
                        "`not {}` 否定了同一个项与自身的统一，该统一总是成功。",
                        inner
                    ),
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Inner equality is reflexive.")],
                ));
            }
        }
        Ok(())
    }

    fn add_exact(
        &mut self,
        key: RefKey,
        value: Lit,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if let Some((existing, existing_index)) = self.exact.get(&key).cloned() {
            if existing != value {
                return Err(self.fact_conflict(
                    "conflicting_equalities",
                    format!("{} has conflicting values `{}` and `{}`", key_display(&key), existing, value),
                    format!("对 `{}` 的两个相等约束分别要求它等于 `{}` 和 `{}`，没有任何取值能同时满足。", key_display(&key), existing, value),
                    vec![existing_index, index],
                    atom,
                    Some(existing_index),
                ));
            }
            return Ok(());
        }

        if let Some((negative, negative_index)) = self.negatives.get(&key).and_then(|values| {
            values
                .iter()
                .find(|(candidate, _)| candidate == &value)
                .cloned()
        }) {
            return Err(self.fact_conflict(
                "conflicting_inequality",
                format!(
                    "{} is constrained to `{}` but also `!= {}`",
                    key_display(&key),
                    value,
                    negative
                ),
                format!(
                    "`{}` 被要求等于 `{}`，同时又被约束为不等于 `{}`。",
                    key_display(&key),
                    value,
                    value
                ),
                vec![negative_index, index],
                atom,
                Some(negative_index),
            ));
        }

        if let Some(bound) = self.lower.get(&key).cloned() {
            if !lit_satisfies_bound(&value, &bound, true) {
                return Err(self.bound_conflict(&key, Some(bound.clone()), None, index, atom));
            }
        }
        if let Some(bound) = self.upper.get(&key).cloned() {
            if !lit_satisfies_bound(&value, &bound, false) {
                return Err(self.bound_conflict(&key, None, Some(bound), index, atom));
            }
        }

        if let Some((allowed, allowed_index)) = self.allowed.get(&key) {
            if !allowed.contains(&value) {
                return Err(self.fact_conflict(
                    "conflicting_membership",
                    format!(
                        "{} = `{}` conflicts with membership in [{}]",
                        key_display(&key),
                        value,
                        allowed
                            .iter()
                            .map(Lit::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    format!(
                        "`{}` 的精确值 `{}` 不在其成员集合 `[{}]` 中。",
                        key_display(&key),
                        value,
                        allowed
                            .iter()
                            .map(Lit::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    vec![*allowed_index, index],
                    atom,
                    Some(*allowed_index),
                ));
            }
        }

        if let Some((tag, type_index)) = self.types.get(&key).cloned() {
            if primitive_type_name(&value) != Some(tag.as_str()) {
                return Err(self.fact_conflict(
                    "type_mismatch",
                    format!(
                        "{} is `{}` but is constrained to type `{}`",
                        key_display(&key),
                        value,
                        tag
                    ),
                    format!(
                        "`{}` 的值 `{}` 类型为 {}，与类型约束 `{}` 矛盾。",
                        key_display(&key),
                        value,
                        primitive_type_name(&value).unwrap_or("unknown"),
                        tag
                    ),
                    vec![type_index, index],
                    atom,
                    Some(type_index),
                ));
            }
        }

        self.exact.insert(key, (value, index));
        Ok(())
    }

    fn add_negative(
        &mut self,
        key: RefKey,
        value: Lit,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if let Some((exact, exact_index)) = self.exact.get(&key) {
            if exact == &value {
                return Err(self.fact_conflict(
                    "conflicting_inequality",
                    format!(
                        "{} is constrained to `{}` and `!= {}`",
                        key_display(&key),
                        exact,
                        value
                    ),
                    format!(
                        "`{}` 被要求等于 `{}`，同时又被约束为不等于 `{}`。",
                        key_display(&key),
                        exact,
                        value
                    ),
                    vec![*exact_index, index],
                    atom,
                    Some(*exact_index),
                ));
            }
        }

        if let Some((allowed, _)) = self.allowed.get(&key) {
            if allowed.len() == 1 && allowed[0] == value {
                return Err(Conflict::new(
                    "conflicting_membership",
                    format!(
                        "membership singleton `{}` conflicts with `!= {}`",
                        value, value
                    ),
                    format!(
                        "`{}` 只能取 `{}`，但另有条件要求它不等于 `{}`。",
                        key_display(&key),
                        value,
                        value
                    ),
                    vec![index],
                    atom,
                    vec![atom_evidence(
                        atom,
                        "Negative constraint conflicts with singleton membership.",
                    )],
                ));
            }
        }

        self.negatives.entry(key).or_default().push((value, index));
        Ok(())
    }

    fn add_bound(
        &mut self,
        key: RefKey,
        bound: Bound,
        is_lower: bool,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if let Some((exact, exact_index)) = self.exact.get(&key).cloned() {
            let satisfies = if is_lower {
                lit_satisfies_bound(&exact, &bound, true)
            } else {
                lit_satisfies_bound(&exact, &bound, false)
            };
            if !satisfies {
                return Err(self.bound_conflict(
                    &key,
                    if is_lower {
                        Some(bound.clone())
                    } else {
                        self.lower.get(&key).cloned()
                    },
                    if !is_lower {
                        Some(bound.clone())
                    } else {
                        self.upper.get(&key).cloned()
                    },
                    exact_index,
                    atom,
                ));
            }
        }

        let opposite = if is_lower {
            self.upper.get(&key).cloned()
        } else {
            self.lower.get(&key).cloned()
        };
        if let Some(opposite) = opposite {
            let (lower, upper) = if is_lower {
                (&bound, &opposite)
            } else {
                (&opposite, &bound)
            };
            if bounds_conflict(lower, upper) {
                return Err(self.bound_conflict(
                    &key,
                    Some(lower.clone()),
                    Some(upper.clone()),
                    index,
                    atom,
                ));
            }
        }

        if let Some((allowed, _)) = self.allowed.get(&key).cloned() {
            let has_feasible = allowed.iter().any(|value| {
                if is_lower {
                    lit_satisfies_bound(value, &bound, true)
                } else {
                    lit_satisfies_bound(value, &bound, false)
                }
            });
            if !has_feasible {
                return Err(Conflict::new(
                    "incompatible_numeric_bounds",
                    format!(
                        "membership values [{}] do not satisfy {}",
                        allowed
                            .iter()
                            .map(Lit::to_string)
                            .collect::<Vec<_>>()
                            .join(", "),
                        bound_display(&bound, is_lower)
                    ),
                    format!(
                        "`{}` 的候选值集合中没有任何值满足边界 `{}`。",
                        key_display(&key),
                        bound_display(&bound, is_lower)
                    ),
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Bound excludes all membership values.")],
                ));
            }
        }

        if is_lower {
            self.lower
                .entry(key)
                .and_modify(|existing| *existing = stronger_lower(existing, &bound))
                .or_insert(bound);
        } else {
            self.upper
                .entry(key)
                .and_modify(|existing| *existing = stronger_upper(existing, &bound))
                .or_insert(bound);
        }
        Ok(())
    }

    fn add_allowed(
        &mut self,
        key: RefKey,
        values: Vec<Lit>,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if let Some((existing, existing_index)) = self.allowed.get(&key).cloned() {
            let intersection: Vec<Lit> = existing
                .iter()
                .filter(|value| values.contains(value))
                .cloned()
                .collect();
            if intersection.is_empty() {
                return Err(Conflict::new(
                    "conflicting_membership",
                    format!(
                        "membership sets [{}] and [{}] do not intersect",
                        values
                            .iter()
                            .map(Lit::to_string)
                            .collect::<Vec<_>>()
                            .join(", "),
                        existing
                            .iter()
                            .map(Lit::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    format!(
                        "对 `{}` 的两个成员集合 `[{}]` 与 `[{}]` 没有交集。",
                        key_display(&key),
                        values
                            .iter()
                            .map(Lit::to_string)
                            .collect::<Vec<_>>()
                            .join(", "),
                        existing
                            .iter()
                            .map(Lit::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    vec![existing_index, index],
                    atom,
                    vec![atom_evidence(
                        atom,
                        "Membership sets have empty intersection.",
                    )],
                ));
            }
            self.allowed.insert(key, (intersection, index));
            return Ok(());
        }

        if let Some((exact, exact_index)) = self.exact.get(&key) {
            if !values.contains(exact) {
                return Err(self.fact_conflict(
                    "conflicting_membership",
                    format!(
                        "{} = `{}` is outside membership list",
                        key_display(&key),
                        exact
                    ),
                    format!(
                        "`{}` 的精确值 `{}` 不在成员列表 `[{}]` 中。",
                        key_display(&key),
                        exact,
                        values
                            .iter()
                            .map(Lit::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    vec![*exact_index, index],
                    atom,
                    Some(*exact_index),
                ));
            }
        }
        if let Some(lower) = self.lower.get(&key) {
            if !values
                .iter()
                .any(|value| lit_satisfies_bound(value, lower, true))
            {
                return Err(Conflict::new(
                    "incompatible_numeric_bounds",
                    "membership set violates lower bound",
                    "成员集合与已有下界冲突。",
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Membership set violates lower bound.")],
                ));
            }
        }
        if let Some(upper) = self.upper.get(&key) {
            if !values
                .iter()
                .any(|value| lit_satisfies_bound(value, upper, false))
            {
                return Err(Conflict::new(
                    "incompatible_numeric_bounds",
                    "membership set violates upper bound",
                    "成员集合与已有上界冲突。",
                    vec![index],
                    atom,
                    vec![atom_evidence(atom, "Membership set violates upper bound.")],
                ));
            }
        }

        self.allowed.insert(key, (values, index));
        Ok(())
    }

    fn add_type(
        &mut self,
        key: RefKey,
        tag: String,
        index: usize,
        atom: &Term,
    ) -> Result<(), Conflict> {
        if let Some((existing, existing_index)) = self.types.get(&key).cloned() {
            if existing != tag {
                return Err(self.fact_conflict(
                    "incompatible_types",
                    format!(
                        "{} has incompatible type constraints `{}` and `{}`",
                        key_display(&key),
                        existing,
                        tag
                    ),
                    format!(
                        "`{}` 同时被约束为 `{}` 和 `{}` 两种不兼容的基础类型。",
                        key_display(&key),
                        existing,
                        tag
                    ),
                    vec![existing_index, index],
                    atom,
                    Some(existing_index),
                ));
            }
            return Ok(());
        }
        self.types.insert(key, (tag, index));
        Ok(())
    }

    fn fact_conflict(
        &self,
        code: &'static str,
        summary: String,
        explanation: String,
        related: Vec<usize>,
        primary_atom: &Term,
        related_index: Option<usize>,
    ) -> Conflict {
        let mut evidence = vec![atom_evidence(primary_atom, "Conflicting constraint.")];
        if let Some(related_index) = related_index {
            evidence.push(Evidence {
                message: "Earlier conflicting constraint.".to_string(),
                expression: None,
                span: None,
            });
            let _ = related_index;
        }
        Conflict::new(code, summary, explanation, related, primary_atom, evidence)
    }

    fn bound_conflict(
        &self,
        key: &RefKey,
        lower: Option<Bound>,
        upper: Option<Bound>,
        primary_index: usize,
        atom: &Term,
    ) -> Conflict {
        let mut related = vec![];
        let mut description = String::new();
        let mut explanation = format!("`{}` 的数值区间约束互相矛盾", key_display(key));
        if let Some(lower) = &lower {
            related.push(lower.atom_index);
            description.push_str(&format!("lower bound {}; ", bound_display(lower, true)));
            explanation.push_str(&format!("：下界 `{}`", bound_display(lower, true)));
        }
        if let Some(upper) = &upper {
            related.push(upper.atom_index);
            description.push_str(&format!("upper bound {}", bound_display(upper, false)));
            explanation.push_str(&format!("，上界 `{}`", bound_display(upper, false)));
        }
        related.push(primary_index);
        Conflict::new(
            "incompatible_numeric_bounds",
            format!(
                "incompatible numeric bounds for {}: {}",
                key_display(key),
                description
            ),
            explanation + "；不存在满足所有边界的数值。",
            related,
            atom,
            vec![atom_evidence(atom, "Contradictory numeric bound.")],
        )
    }

    fn unify_terms(
        &mut self,
        left: &Term,
        right: &Term,
        depth: u8,
        related: Vec<usize>,
    ) -> Result<(), Conflict> {
        if depth > 32 {
            return Ok(());
        }
        let left = self.resolve(left);
        let right = self.resolve(right);
        if left == right {
            return Ok(());
        }

        match (left.value(), right.value()) {
            (Value::Variable(symbol), _) if symbol.0 != "_" => {
                if right.contains_variable(symbol) {
                    return Ok(());
                }
                if let Some(origin) = related.first().copied() {
                    self.binding_origins.insert(symbol.0.clone(), origin);
                }
                self.bindings.insert(symbol.0.clone(), right);
                Ok(())
            }
            (_, Value::Variable(symbol)) if symbol.0 != "_" => {
                if left.contains_variable(symbol) {
                    return Ok(());
                }
                if let Some(origin) = related.first().copied() {
                    self.binding_origins.insert(symbol.0.clone(), origin);
                }
                self.bindings.insert(symbol.0.clone(), left);
                Ok(())
            }
            (Value::List(left_values), Value::List(right_values)) => {
                if has_rest_var(left_values) || has_rest_var(right_values) {
                    return Ok(());
                }
                if left_values.len() != right_values.len() {
                    return Err(Conflict::new(
                        "unification_shape_mismatch",
                        "list lengths differ during unification",
                        "两个列表的长度不同且没有 rest 变量，无法统一。",
                        related,
                        &left,
                        vec![],
                    ));
                }
                for (left_value, right_value) in left_values.iter().zip(right_values) {
                    self.unify_terms(left_value, right_value, depth + 1, related.clone())?;
                }
                Ok(())
            }
            (Value::Dictionary(left_dictionary), Value::Dictionary(right_dictionary)) => {
                let left_keys: BTreeSet<&Symbol> = left_dictionary.fields.keys().collect();
                let right_keys: BTreeSet<&Symbol> = right_dictionary.fields.keys().collect();
                if left_keys != right_keys {
                    return Err(Conflict::new(
                        "unification_shape_mismatch",
                        "dictionary key sets differ during unification",
                        "两个字典的键集合不同，无法统一。",
                        related,
                        &left,
                        vec![],
                    ));
                }
                for (key, left_value) in &left_dictionary.fields {
                    let right_value = right_dictionary.fields.get(key).expect("matching key");
                    self.unify_terms(left_value, right_value, depth + 1, related.clone())?;
                }
                Ok(())
            }
            (Value::Call(left_call), Value::Call(right_call)) => {
                if left_call.name != right_call.name
                    || left_call.args.len() != right_call.args.len()
                {
                    return Err(Conflict::new(
                        "unification_shape_mismatch",
                        "calls have different names or arities",
                        "两个调用的名称或参数数量不同，无法统一。",
                        related,
                        &left,
                        vec![],
                    ));
                }
                for (left_arg, right_arg) in left_call.args.iter().zip(&right_call.args) {
                    self.unify_terms(left_arg, right_arg, depth + 1, related.clone())?;
                }
                Ok(())
            }
            _ => {
                if let (Some(left_lit), Some(right_lit)) = (literal_of(&left), literal_of(&right)) {
                    if left_lit != right_lit {
                        return Err(Conflict::new(
                            "conflicting_equalities",
                            format!("`{}` and `{}` cannot unify", left_lit, right_lit),
                            format!(
                                "统一要求两个常量相等，但 `{}` 与 `{}` 不同。",
                                left_lit, right_lit
                            ),
                            related,
                            &left,
                            vec![],
                        ));
                    }
                    return Ok(());
                }
                if native_constructor(&left).is_some()
                    && native_constructor(&right).is_some()
                    && native_constructor(&left) != native_constructor(&right)
                {
                    return Err(Conflict::new(
                        "unification_shape_mismatch",
                        "values have incompatible constructors",
                        "统一的两个项属于不同的原生构造类型（如列表、字典、字符串、数字或布尔），不可能相等。",
                        related,
                        &left,
                        vec![],
                    ));
                }
                Ok(())
            }
        }
    }
}

fn conflict_message(_code: &str, message: &str, atom: &Term, index: usize) -> Conflict {
    Conflict::new(
        "internal_analysis_error",
        message,
        message,
        vec![index],
        atom,
        vec![],
    )
}

fn atom_evidence(atom: &Term, message: &str) -> Evidence {
    Evidence {
        message: message.to_string(),
        expression: Some(atom.to_string()),
        span: span_of_term(atom),
    }
}

fn span_from_context(context: &Context) -> SourceSpan {
    let (line, column) = loc_to_pos(&context.source.src, context.left);
    let (end_line, end_column) = loc_to_pos(&context.source.src, context.right);
    let snippet = crate::formatting::source_lines(&context.source, context.left, 0);
    SourceSpan {
        file: context.source.filename.clone(),
        line: line + 1,
        column: column + 1,
        end_line: end_line + 1,
        end_column: end_column + 1,
        offset: context.left,
        end_offset: context.right,
        snippet: Some(snippet),
    }
}

fn span_of_rule(rule: &Rule) -> Option<SourceSpan> {
    match &rule.source_info {
        SourceInfo::Parser(context) => Some(span_from_context(context)),
        _ => None,
    }
}

fn context_of_term(term: &Term) -> Option<Context> {
    if let Some(context) = term.parsed_context() {
        return Some(context.clone());
    }
    match term.value() {
        Value::Expression(operation) => operation.args.iter().find_map(context_of_term),
        Value::List(values) => values.iter().find_map(context_of_term),
        Value::Dictionary(dictionary) => dictionary.fields.values().find_map(context_of_term),
        Value::Call(call) => call.args.iter().find_map(context_of_term).or_else(|| {
            call.kwargs
                .as_ref()
                .and_then(|kwargs| kwargs.values().find_map(context_of_term))
        }),
        Value::Pattern(pattern) => match pattern {
            Pattern::Dictionary(dictionary) => dictionary.fields.values().find_map(context_of_term),
            Pattern::Instance(instance) => {
                instance.fields.fields.values().find_map(context_of_term)
            }
        },
        _ => None,
    }
}

fn span_of_term(term: &Term) -> Option<SourceSpan> {
    context_of_term(term).map(|context| span_from_context(&context))
}

fn key_display(key: &RefKey) -> String {
    match key {
        RefKey::Variable(name) => name.clone(),
        RefKey::Field { base, field } => format!("{}.{}", key_display(base), field),
    }
}

fn reference_key(term: &Term) -> Option<RefKey> {
    match term.value() {
        Value::Variable(symbol) if symbol.0 != "_" => Some(RefKey::Variable(symbol.0.clone())),
        Value::Expression(operation)
            if operation.operator == Operator::Dot && operation.args.len() == 2 =>
        {
            let field = match operation.args[1].value() {
                Value::String(field) => field.clone(),
                _ => return None,
            };
            let base = reference_key(&operation.args[0])?;
            Some(RefKey::Field {
                base: Box::new(base),
                field,
            })
        }
        _ => None,
    }
}

fn primitive_type_tag(tag: &str) -> Option<&'static str> {
    match tag {
        "Integer" => Some("Integer"),
        "Float" => Some("Float"),
        "String" => Some("String"),
        "Boolean" => Some("Boolean"),
        "List" => Some("List"),
        "Dictionary" => Some("Dictionary"),
        _ => None,
    }
}

fn pattern_tag(term: &Term) -> Option<String> {
    match term.value() {
        Value::Pattern(Pattern::Instance(instance)) => Some(instance.tag.0.clone()),
        Value::Variable(symbol) => Some(symbol.0.clone()),
        _ => None,
    }
}

fn primitive_type_name(value: &Lit) -> Option<&'static str> {
    match value {
        Lit::Number(Numeric::Integer(_)) => Some("Integer"),
        Lit::Number(Numeric::Float(_)) => Some("Float"),
        Lit::String(_) => Some("String"),
        Lit::Boolean(_) => Some("Boolean"),
        Lit::List(_) => Some("List"),
        Lit::Dictionary(_) => Some("Dictionary"),
    }
}

fn native_constructor(term: &Term) -> Option<&'static str> {
    match term.value() {
        Value::Number(_) => Some("Number"),
        Value::String(_) => Some("String"),
        Value::Boolean(_) => Some("Boolean"),
        Value::List(_) => Some("List"),
        Value::Dictionary(_) => Some("Dictionary"),
        _ => None,
    }
}

fn literal_of(term: &Term) -> Option<Lit> {
    match term.value() {
        Value::Number(number) => Some(Lit::Number(*number)),
        Value::String(value) => Some(Lit::String(value.clone())),
        Value::Boolean(value) => Some(Lit::Boolean(*value)),
        Value::List(values) => Some(Lit::List(
            values.iter().map(literal_of).collect::<Option<Vec<_>>>()?,
        )),
        Value::Dictionary(dictionary) => {
            let mut fields = BTreeMap::new();
            for (key, value) in &dictionary.fields {
                fields.insert(key.0.clone(), literal_of(value)?);
            }
            Some(Lit::Dictionary(fields))
        }
        Value::Expression(operation) => eval_constant_expression(operation),
        _ => None,
    }
}

fn eval_constant_expression(operation: &Operation) -> Option<Lit> {
    match operation.operator {
        Operator::Add
        | Operator::Sub
        | Operator::Mul
        | Operator::Div
        | Operator::Mod
        | Operator::Rem => {
            if operation.args.len() != 2 {
                return None;
            }
            let left = match literal_of(&operation.args[0])? {
                Lit::Number(number) => number,
                _ => return None,
            };
            let right = match literal_of(&operation.args[1])? {
                Lit::Number(number) => number,
                _ => return None,
            };
            let result = match operation.operator {
                Operator::Add => left.add(right),
                Operator::Sub => left.sub(right),
                Operator::Mul => left.mul(right),
                Operator::Div => left.div(right),
                Operator::Mod => left.modulo(right),
                Operator::Rem => left.rem(right),
                _ => unreachable!(),
            }?;
            Some(Lit::Number(result))
        }
        Operator::Dot if operation.args.len() == 2 => {
            let base = literal_of(&operation.args[0])?;
            let field = match operation.args[1].value() {
                Value::String(field) => field.clone(),
                _ => return None,
            };
            match base {
                Lit::Dictionary(fields) => fields.get(&field).cloned(),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_ground_bool(term: &Term) -> Option<bool> {
    match term.value() {
        Value::Boolean(value) => Some(*value),
        Value::Expression(operation) => eval_operation_bool(operation),
        _ => None,
    }
}

fn eval_operation_bool(operation: &Operation) -> Option<bool> {
    match operation.operator {
        Operator::And => operation
            .args
            .iter()
            .map(eval_ground_bool)
            .collect::<Option<Vec<_>>>()
            .map(|values| values.into_iter().all(|value| value)),
        Operator::Or => operation
            .args
            .iter()
            .map(eval_ground_bool)
            .collect::<Option<Vec<_>>>()
            .map(|values| values.into_iter().any(|value| value)),
        Operator::Not if operation.args.len() == 1 => {
            eval_ground_bool(&operation.args[0]).map(|value| !value)
        }
        Operator::Unify | Operator::Eq if operation.args.len() == 2 => {
            Some(literal_of(&operation.args[0])? == literal_of(&operation.args[1])?)
        }
        Operator::Neq if operation.args.len() == 2 => {
            Some(literal_of(&operation.args[0])? != literal_of(&operation.args[1])?)
        }
        Operator::Lt | Operator::Gt | Operator::Leq | Operator::Geq => {
            if operation.args.len() != 2 {
                return None;
            }
            let left = literal_of(&operation.args[0])?;
            let right = literal_of(&operation.args[1])?;
            compare_literals(operation.operator, &left, &right)
        }
        Operator::In if operation.args.len() == 2 => {
            let left = literal_of(&operation.args[0])?;
            let right = literal_of(&operation.args[1])?;
            match right {
                Lit::List(values) => Some(values.contains(&left)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn compare_literals(operator: Operator, left: &Lit, right: &Lit) -> Option<bool> {
    match (left, right) {
        (Lit::Number(left), Lit::Number(right)) => {
            let ordering = left.partial_cmp(right)?;
            Some(match operator {
                Operator::Lt => ordering == Ordering::Less,
                Operator::Gt => ordering == Ordering::Greater,
                Operator::Leq => ordering != Ordering::Greater,
                Operator::Geq => ordering != Ordering::Less,
                Operator::Eq => ordering == Ordering::Equal,
                Operator::Neq => ordering != Ordering::Equal,
                _ => return None,
            })
        }
        (Lit::String(left), Lit::String(right)) => {
            let ordering = left.cmp(right);
            Some(match operator {
                Operator::Lt => ordering == Ordering::Less,
                Operator::Gt => ordering == Ordering::Greater,
                Operator::Leq => ordering != Ordering::Greater,
                Operator::Geq => ordering != Ordering::Less,
                Operator::Eq => ordering == Ordering::Equal,
                Operator::Neq => ordering != Ordering::Equal,
                _ => return None,
            })
        }
        (Lit::Boolean(left), Lit::Boolean(right)) => compare_literals(
            operator,
            &Lit::Number(Numeric::Integer(i64::from(*left))),
            &Lit::Number(Numeric::Integer(i64::from(*right))),
        ),
        _ => None,
    }
}

fn lit_satisfies_bound(value: &Lit, bound: &Bound, lower: bool) -> bool {
    let Lit::Number(number) = value else {
        return false;
    };
    let Some(ordering) = number.partial_cmp(&bound.value) else {
        return false;
    };
    if lower {
        match bound.inclusive {
            true => ordering != Ordering::Less,
            false => ordering == Ordering::Greater,
        }
    } else {
        match bound.inclusive {
            true => ordering != Ordering::Greater,
            false => ordering == Ordering::Less,
        }
    }
}

fn bounds_conflict(lower: &Bound, upper: &Bound) -> bool {
    match lower.value.partial_cmp(&upper.value) {
        Some(Ordering::Greater) => true,
        Some(Ordering::Equal) => !lower.inclusive || !upper.inclusive,
        Some(Ordering::Less) => false,
        None => false,
    }
}

fn stronger_lower(current: &Bound, candidate: &Bound) -> Bound {
    match current.value.partial_cmp(&candidate.value) {
        Some(Ordering::Greater) => current.clone(),
        Some(Ordering::Less) => candidate.clone(),
        Some(Ordering::Equal) => {
            if current.inclusive && !candidate.inclusive {
                candidate.clone()
            } else {
                current.clone()
            }
        }
        None => candidate.clone(),
    }
}

fn stronger_upper(current: &Bound, candidate: &Bound) -> Bound {
    match current.value.partial_cmp(&candidate.value) {
        Some(Ordering::Less) => current.clone(),
        Some(Ordering::Greater) => candidate.clone(),
        Some(Ordering::Equal) => {
            if current.inclusive && !candidate.inclusive {
                candidate.clone()
            } else {
                current.clone()
            }
        }
        None => candidate.clone(),
    }
}

fn bound_display(bound: &Bound, lower: bool) -> String {
    if lower {
        if bound.inclusive {
            format!(">= {}", bound.value)
        } else {
            format!("> {}", bound.value)
        }
    } else if bound.inclusive {
        format!("<= {}", bound.value)
    } else {
        format!("< {}", bound.value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::polar::Polar;

    fn analyze(source: &str) -> AnalysisReport {
        analyze_str(source)
    }

    #[test]
    fn detects_conflicting_equality_with_reasons() {
        let report = analyze(
            r#"allow(actor, action, resource) if
                action = "read" and action = "write";"#,
        );
        let rules: Vec<_> = report.unsatisfiable_rules().collect();
        assert_eq!(rules.len(), 1, "{}", report.render_text());
        assert!(rules[0].explanation.contains("action"));
        assert!(rules[0].explanation.contains("read") || rules[0].message.contains("read"));
        assert!(rules[0].span.is_some());
    }

    #[test]
    fn detects_impossible_numeric_interval() {
        let report = analyze(r#"f(x) if x > 10 and x < 5;"#);
        assert_eq!(
            report.unsatisfiable_rules().count(),
            1,
            "{}",
            report.render_text()
        );
        assert!(report.issues[0].reason_code == "incompatible_numeric_bounds");
    }

    #[test]
    fn detects_dead_or_branch_with_location() {
        let report = analyze(
            r#"allow(actor, action, resource) if
                (action = "delete" and action = "read")
                or action = "read";"#,
        );
        let branches: Vec<_> = report.unreachable_branches().collect();
        assert_eq!(branches.len(), 1, "{}", report.render_text());
        assert!(branches[0].span.is_some());
        assert!(branches[0].explanation.contains("or"));
        assert_eq!(report.unsatisfiable_rules().count(), 0);
    }

    #[test]
    fn normal_rbac_policy_has_no_findings() {
        let report = analyze(
            r#"
            allow(actor: User, action: String, resource: Document) if
                has_permission(actor, action, resource) and
                (action in ["read", "write"] or action = "admin") and
                not actor.blocked;
            "#,
        );
        assert!(!report.has_issues(), "{}", report.render_text());
        assert_eq!(report.issues.len(), 0, "{}", report.render_text());
    }

    #[test]
    fn polar_api_can_analyze_loaded_kb() {
        let polar = Polar::new();
        polar.load_str(r#"f(x) if x = 1 and x = 2;"#).unwrap();
        let report = polar.analyze_static();
        assert_eq!(report.unsatisfiable_rules().count(), 1);
    }
}
