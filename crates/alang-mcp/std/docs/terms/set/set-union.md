## #1 2026-11-25T00:00:00Z @1d11614ec3ad18878aed8047a83fdf2ed290e5ab42dd6d5153b477f48d766db3.0
(set-union a b) walks b, adding each of its m elements to a: O(m log (n + m)), so pass the smaller set second.
