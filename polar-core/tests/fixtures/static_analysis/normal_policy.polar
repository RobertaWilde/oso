# A realistic policy with dynamic host data, unknown calls, OR paths, and negation.

allow(actor: User, action: String, resource: Document) if
    has_permission(actor, action, resource) and
    (
        action in ["read", "write"]
        or action = "admin"
    ) and
    actor.role = "admin" and
    not actor.blocked;

read_document(actor, document) if
    allow(actor, "read", document) and
    document.owner_id = actor.id;
