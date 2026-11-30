## #1 2026-11-25T00:00:00Z @c5db1b279baeedccde8796059558cc768db75be2e1d6eac0042ca3b01b14a9b1.0
(lerp a b t) is a + t (b - a), with exact endpoints: a when t is 0.0 or -0.0, b when t is 1.0 (even for infinite a or b). t outside [0, 1] extrapolates.
