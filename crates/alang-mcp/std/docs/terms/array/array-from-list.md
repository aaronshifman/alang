## #1 2026-11-25T00:00:00Z @b289098aa41fdf18eb5bf81194d64fb1d53134f7b5e81e55acbfba2884769ce9.0
Returns (None) exactly for an empty list: there is no empty array of a fresh element type (array-new needs an element to fill with). The array is new on every call. O(n) (array-push! per element).
