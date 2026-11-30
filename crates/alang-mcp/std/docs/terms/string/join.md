## #1 2026-11-25T00:00:00Z @26c91636510f91007f91e3a7e61c948b86116c91ccd370fd8556ee726588cac1.0
(join sep parts) puts sep between the parts: (join ", " ("a" "b")) is "a, b", (join sep Nil) is "". It concatenates pairwise, so it costs O(total length × log parts), not a copy of the tail per part.
