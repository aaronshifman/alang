## #1 2026-11-25T00:00:00Z @0cba135115ad05e3362b9e612960157cbbb420167225b085c1e1304954fb3760.0
An incremental response parser's state. Make one with response-parser and feed it with parse-response; its fields are internal (the head limit, the bytes held, where it is). A parser is a value: feeding one chunk gives a new step and leaves the old parser as it was.
