## #1 2026-11-25T00:00:00Z @129517686e3820094a28a60b9b509ffcfd384dcf897be82c4c75ab4c0d07c20f.0
`(heap-from-list-by cmp xs)`: the elements of xs in a heap ordered by cmp, as heap-empty-by's (cmp pure, (cmp x y) < 0 meaning x pops before y). Never compare-ordered, even with cmp = compare. O(n log n).
