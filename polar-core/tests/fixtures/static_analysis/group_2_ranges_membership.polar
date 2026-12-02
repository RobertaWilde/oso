# Group 2: impossible numeric ranges, ground comparisons, and membership sets.

range_conflict(value) if
    value >= 100 and
    value <= 42;

comparison_conflict() if
    10 < 3;

empty_membership(value) if
    value in [];

disjoint_membership(value) if
    value in ["admin", "auditor"] and
    value in ["user", "guest"];
