# Group 3: unreachable OR branches and calls to proven-unsatisfiable rules.

allow(actor, action, resource) if
    (action = "delete" and action = "read")
    or action = "read";

context_dead_branch(active) if
    (active = true or active = false) and
    active = false;

unreachable_callee() if
    "owner" = "member";

unreachable_caller() if
    unreachable_callee();
