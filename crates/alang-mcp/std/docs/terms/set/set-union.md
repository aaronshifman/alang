## #1 2026-11-25T00:00:00Z @f7623e49ecf61489367aaa6855ec3f2499f40abede979bc20c39c778713d5600.0
(set-union a b) walks b, adding each of its m elements to a: O(m log (n + m)), so pass the smaller set second.
