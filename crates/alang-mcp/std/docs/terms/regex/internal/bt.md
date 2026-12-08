## #1 2026-11-25T00:00:00Z @ea45a5054a986902dac368599bb7cccbfb4dc01fa2b45e5c6c3e5178a269c8fc.2
total: every call to bt spends one unit of its finite fuel and stops at once when none is left; bt-rep and bt-loop call only bt or the continuation, and the continuations bt, bt-rep and bt-loop build call bt (spending fuel) or the continuation they were given.
