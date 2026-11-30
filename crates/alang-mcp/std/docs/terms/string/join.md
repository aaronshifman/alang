## #1 2026-11-25T00:00:00Z @8db253260337735b30f2a2e48dbe40ad3c0530c776573f226a39b1543f752f14.0
(join sep parts) puts sep between the parts: (join ", " ("a" "b")) is "a, b", (join sep Nil) is "". It concatenates pairwise, so it costs O(total length × log parts), not a copy of the tail per part. About 240,000 one-char parts (built with map over range) fit the default eval budget.
