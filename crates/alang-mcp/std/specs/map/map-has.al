(namespace map)
(spec map-has : (forall (k v) (-> k (Map k v) (! [] Bool)))
  (prop example (fn () (not (map-has 2 (of-keys (Cons 1 (Cons 3 (Nil))))))))
  (prop present
    (fn (as k v bs)
      (map-has k (map-from-list (append as (Cons (Pair k v) bs)))))))
