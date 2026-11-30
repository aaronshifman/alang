## #1 2026-11-25T00:00:00Z @9835a0849135d28bfde352bf2ddcb74a6b9c83bb76ad0010292e8ac28307b0f3.0
(set-union a b) walks b, adding each of its m elements to a: O(m log (n + m)), so pass the smaller set second.
