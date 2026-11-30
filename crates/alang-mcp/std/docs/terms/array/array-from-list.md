## #1 2026-11-25T00:00:00Z @86ec62859616cc044604224bc50589d9ca76d4a56e63a690198e6c887866dc86.0
Returns (None) exactly for an empty list: there is no empty array of a fresh element type (array-new needs an element to fill with). The array is new on every call. O(n) (array-push! per element).
