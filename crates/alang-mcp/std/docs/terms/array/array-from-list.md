## #1 2026-11-25T00:00:00Z @d517b6ebcc369a76be9bb3a51384ded9859ecae83471cc78e1b43a9009b263c9.0
Returns (None) exactly for an empty list: there is no empty array of a fresh element type (array-new needs an element to fill with). The array is new on every call. O(n) (array-push! per element).
