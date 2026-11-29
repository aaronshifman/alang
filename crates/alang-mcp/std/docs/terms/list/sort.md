## #1 2026-11-25T00:00:00Z @901a79830095edd54bff42eb65e7625cd237d28fbf7581992b6713d51e899dfe.0
Orders by the builtin `compare`: structural, so constructors order by their position in the data declaration, then by their fields left to right. Stable merge sort, O(n log n). For another order, use `sort-by` with a key (e.g. `(sort-by (fn (x) (- -1 x)) xs)` sorts Ints descending without overflow).
