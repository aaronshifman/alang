(namespace map)
(spec map-empty : (forall (k v) (Map k v))
  (prop empty (fn () (agrees (the (Map Int Int) map-empty) (Nil))))
  (prop no-key (fn (k) (eq (map-get k (the (Map Int Int) map-empty)) (None)))))
