(namespace hashtrie)
(spec ht-has : (forall (k v) (-> k (HashTrie k v) (! [] Bool)))
  (prop is-get
    (fn (kvs k)
      (let ((t (ht-from-list (small kvs))) (j (% k 5)))
        (eq (ht-has j t) (not (eq (ht-get j t) (None))))))))
