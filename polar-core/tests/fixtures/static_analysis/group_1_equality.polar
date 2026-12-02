# Group 1: contradictory equality and literal specializer constraints.

allow(actor, action, resource) if
    action = "read" and
    action = "write";

role_conflict(actor) if
    actor.role = "medical_staff" and
    actor.role = "patient";

constant_conflict() if
    7 = 8;

specializer_conflict(action: "read") if
    action = "write";
