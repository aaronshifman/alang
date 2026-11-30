## #1 2026-11-25T00:00:00Z @512d3bbf6eee8db55dcc2e81966ae2e29b7ebf1bd5a5b0a49a5f150ffffcc037.0
An empty heap ordered by cmp, where (cmp x y) < 0 means x pops before y: `(heap-empty-by (fn (a b) (compare b a)))` is a max-heap.
