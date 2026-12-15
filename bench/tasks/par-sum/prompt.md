Define `par.sum-squares : (-> Int Int Int)`. `(par.sum-squares n k)` returns 0² + 1² + … + (n−1)² (so `(par.sum-squares 0 k)` is 0), computed in parallel: split the numbers 0 … n−1 into `k` chunks, sum each chunk's squares in its own spawned task inside a `scope`, and add up the tasks' results. `k` is at least 1 and may be larger than `n` (then some chunks are empty).

Only the result is judged, for several values of `n` and `k`.
