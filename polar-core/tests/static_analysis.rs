use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use polar_core::sources::Source;
use polar_core::static_analysis::AnalysisIssue;

fn fixture_directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join("static_analysis")
}

fn fixture_source(file_name: &str) -> Source {
    let path = fixture_directory().join(file_name);
    let contents = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("failed to read {}: {}", path.display(), error));
    Source::new_with_name(path.display().to_string(), contents)
}

#[test]
fn three_acceptance_groups_detect_all_unsatisfiable_rules_with_reasons() {
    let report = polar_core::static_analysis::analyze_sources(vec![
        fixture_source("group_1_equality.polar"),
        fixture_source("group_2_ranges_membership.polar"),
        fixture_source("group_3_branches_calls.polar"),
    ]);

    let expected_unsatisfiable_rules = [
        "allow",
        "role_conflict",
        "constant_conflict",
        "specializer_conflict",
        "range_conflict",
        "comparison_conflict",
        "empty_membership",
        "disjoint_membership",
        "unreachable_callee",
        "unreachable_caller",
    ];

    let unsat_by_name: BTreeMap<&str, &AnalysisIssue> = report
        .unsatisfiable_rules()
        .map(|issue| (issue.rule_name.as_str(), issue))
        .collect();

    assert_eq!(
        unsat_by_name.len(),
        expected_unsatisfiable_rules.len(),
        "{}",
        report.render_text()
    );

    for rule_name in expected_unsatisfiable_rules {
        let issue = unsat_by_name.get(rule_name).unwrap_or_else(|| {
            panic!(
                "missing unsatisfiable rule `{}`:\n{}",
                rule_name,
                report.render_text()
            )
        });
        assert!(
            !issue.explanation.is_empty(),
            "missing explanation for {}",
            rule_name
        );
        assert!(
            !issue.reason_code.is_empty(),
            "missing reason code for {}",
            rule_name
        );
        assert!(issue.span.is_some(), "missing location for {}", rule_name);
        assert!(
            !issue.evidence.is_empty() || issue.span.is_some(),
            "missing evidence for {}",
            rule_name
        );
    }

    assert_eq!(unsat_by_name["allow"].reason_code, "conflicting_equalities");
    assert!(unsat_by_name["allow"].explanation.contains("action"));
    assert_eq!(
        unsat_by_name["role_conflict"].reason_code,
        "conflicting_equalities"
    );
    assert!(unsat_by_name["role_conflict"]
        .explanation
        .contains("actor.role"));
    assert_eq!(
        unsat_by_name["range_conflict"].reason_code,
        "incompatible_numeric_bounds"
    );
    assert_eq!(
        unsat_by_name["comparison_conflict"].reason_code,
        "always_false_condition"
    );
    assert_eq!(
        unsat_by_name["empty_membership"].reason_code,
        "empty_membership"
    );
    assert_eq!(
        unsat_by_name["disjoint_membership"].reason_code,
        "conflicting_membership"
    );
    assert_eq!(
        unsat_by_name["unreachable_caller"].reason_code,
        "unsatisfiable_call"
    );
    assert!(unsat_by_name["unreachable_caller"]
        .explanation
        .contains("unreachable_callee"));

    let branches: Vec<_> = report.unreachable_branches().collect();
    assert_eq!(branches.len(), 2, "{}", report.render_text());
    assert!(branches
        .iter()
        .all(|branch| { branch.span.is_some() && branch.explanation.contains("or") }));
    assert!(branches
        .iter()
        .any(|branch| branch.rule_name == "allow" && branch.message.contains("branch 1")));
    assert!(branches
        .iter()
        .any(|branch| branch.rule_name == "context_dead_branch"));
}

#[test]
fn normal_policy_has_zero_static_analysis_findings() {
    let report =
        polar_core::static_analysis::analyze_sources(vec![fixture_source("normal_policy.polar")]);
    assert!(
        report.issues.is_empty(),
        "normal policy produced false positives:\n{}",
        report.render_text()
    );
}

#[test]
fn cli_directory_scan_emits_json_and_nonzero_status_for_findings() {
    let binary = env!("CARGO_BIN_EXE_polar-analyze");
    let output = Command::new(binary)
        .arg("--json")
        .arg(fixture_directory())
        .output()
        .expect("failed to run polar-analyze");

    assert!(
        !output.status.success(),
        "expected findings to produce a nonzero exit status\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("CLI should emit JSON");
    assert_eq!(report["summary"]["sources"], 4);
    assert_eq!(report["summary"]["rules"], 14);
    assert_eq!(report["summary"]["unsatisfiable_rules"], 10);
    assert_eq!(report["summary"]["unreachable_branches"], 2);

    let issues = report["issues"].as_array().expect("issues array");
    assert!(issues.iter().any(|issue| {
        issue["rule_name"] == "unreachable_caller"
            && issue["reason_code"] == "unsatisfiable_call"
            && issue["explanation"]
                .as_str()
                .is_some_and(|text| text.contains("unreachable_callee"))
    }));
}

#[test]
fn cli_normal_policy_exits_successfully_with_empty_json() {
    let binary = env!("CARGO_BIN_EXE_polar-analyze");
    let output = Command::new(binary)
        .arg("--json")
        .arg(fixture_directory().join("normal_policy.polar"))
        .output()
        .expect("failed to run polar-analyze");

    assert!(output.status.success());
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("CLI should emit JSON");
    assert_eq!(report["issues"].as_array().map(Vec::len), Some(0));
}
