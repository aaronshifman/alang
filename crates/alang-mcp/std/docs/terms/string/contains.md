## #1 2026-11-25T00:00:00Z @7c0d6048d2be9528f7d6b311a1e09ec5ea4a5b641036c188fc8f11b68b911b29.0
(contains needle s): whether needle occurs in s; "" occurs in every string. (string-find needle s) gives where. Its row has exn only because it uses chars; it never fails. A non-matching search over roughly 107k chars fits one call's default step budget.
