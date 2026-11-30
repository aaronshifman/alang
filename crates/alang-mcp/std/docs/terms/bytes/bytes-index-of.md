## #1 2026-11-25T00:00:00Z @6a4fce985dad4dbfa46178147919fc184ea641bfc73572be83dbd3d92e3e6fb5.0
(bytes-index-of needle b): the first offset at which needle occurs in b, or (None). An empty needle is at (Some 0). It stops at the first match; about 20 eval steps per offset tried (each compares one slice of length needle). exn comes from the slicing builtins; these never raise on any input.
