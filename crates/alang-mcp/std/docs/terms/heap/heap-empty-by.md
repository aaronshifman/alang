## #1 2026-11-25T00:00:00Z @4bdfade33b42d77d6a8be297128b642a335df0abbdba4d73fcfb535831e3282e.0
An empty heap ordered by cmp: (cmp x y) < 0 means x pops first, so `(heap-empty-by (fn (a b) (compare b a)))` is a max-heap.
