---
title: Static Analysis
description: Detect provably unsatisfiable Polar rules and unreachable OR branches.
---

# Static Analysis

Oso's Polar core includes a conservative static analyzer for policy files. It uses the existing Polar parser and reports rules whose conditions cannot all be true, as well as `or` alternatives that cannot contribute to a successful rule.

The analyzer is intentionally conservative. It proves contradictions from constants, unification, equality/inequality, numeric bounds, finite membership sets, primitive type constraints, and calls to rules whose every clause is unsatisfiable. Application calls, registered classes, dynamic fields, and other unresolved operations are treated as potentially satisfiable, so ordinary authorization policies do not produce false positives.

## Command Line

Build and run the `polar-analyze` binary from the Rust workspace:

```bash
cargo run -p polar-core --bin polar-analyze -- policy.polar
```

Analyze several files or a directory containing `.polar` files:

```bash
cargo run -p polar-core --bin polar-analyze -- \
  policies/group-1 policies/group-2 policies/group-3
```

Emit structured JSON for CI or editor integrations:

```bash
cargo run -p polar-core --bin polar-analyze -- --json policy.polar
```

The text report includes the rule and branch location, the conflicting constraints, a causal explanation, and a suggested fix. The command exits with status `1` when findings are reported and `0` when no findings are found.

The Rust `oso` CLI also exposes the same analysis:

```bash
cargo run -p oso --features cli -- analyze policy.polar
```

## Rust API

Analyze parsed sources directly:

```rust
use polar_core::sources::Source;
use polar_core::static_analysis::analyze_sources;

let report = analyze_sources(vec![Source::new_with_name("policy.polar", policy_source)]);

for issue in &report.issues {
    println!("{} {}: {}", issue.code, issue.rule_name, issue.explanation);
}

assert!(!report.has_issues());
```

After loading rules into a `Polar` or `Oso` instance, analyze the current knowledge base:

```rust
let report = polar.analyze_static();
```

The JSON-serializable report contains `summary` counts and `issues`. Each issue includes a stable `code`, `kind` (`unsatisfiable_rule`, `unreachable_branch`, or `parse_error`), source span, short message, stable `reason_code`, detailed Chinese/English explanation, evidence, and confidence.

## Example

This rule is detected as unsatisfiable because `action` cannot be both `"read"` and `"write"`:

```polar
allow(actor, action, resource) if
    action = "read" and
    action = "write";
```

This first `or` branch is reported as unreachable, while the second branch remains usable:

```polar
allow(actor, action, resource) if
    (action = "delete" and action = "read")
    or action = "read";
```

Static analysis is a guard for obvious logical mistakes; it does not replace runtime authorization tests or application-level policy review.
