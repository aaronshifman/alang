## #1 2026-11-25T00:00:00Z @a3b6e2f75274aa5a28f2919dd834d202bb21b82d533a3ed4dc457f4e16619c8c.0
The non-empty runs of non-is-space chars, in order: (words "  a\tb\n") is ("a" "b"), (words "") is Nil. is-space chars: space \t \n \r VT FF; other Unicode spaces, such as U+00A0 (no-break space), are not separators. Roughly 76k chars fit one call's default step budget.
