## #1 2026-11-25T00:00:00Z @cb0ede8b513fccb01624707b247986b07e00951eaf32ad4ae07d7cb69a2e6df2.0
(set-union a b) walks b, adding each of its m elements to a: O(m log (n + m)), so pass the smaller set second.
