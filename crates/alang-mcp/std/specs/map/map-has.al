(namespace map)
(spec map-has : (forall (k v) (-> (Map k v) k (! [] Bool))) (prop example (fn () (not (map-has (of-keys (Cons 1 (Cons 3 (Nil)))) 2)))) (prop present (fn (as k v bs) (map-has (map-from-list (append as (Cons (Pair k v) bs))) k))))
