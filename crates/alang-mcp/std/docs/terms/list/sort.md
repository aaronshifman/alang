## #1 2026-11-25T00:00:00Z @538ea194380b7c487bf45dc07a3ac975d7d73b1b0455f1df5b858c31acf270a5.0
Orders by the builtin `compare`: structural, so constructors order by their position in the data declaration, then by their fields left to right. Stable merge sort, O(n log n). For another order, use `sort-by` with a key (e.g. `(sort-by (fn (x) (- -1 x)) xs)` sorts Ints descending without overflow).
