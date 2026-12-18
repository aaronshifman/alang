(namespace hashtrie)
(law ht-removal-is-canonical
  (fn (kvs k)
    (let ((j (bit-and k 15))
          (kvs
            (map (fn (p) (match p ((Pair x y) (Pair (bit-and x 15) y)))) kvs)))
      (all
        (fn (ks)
          (eq (root (trie-remove ks j (build ks kvs)))
            (root (build ks (filter (fn (p) (not (eq (key-of p) j))) kvs)))))
        (Cons keys (Cons colliding (Cons deep (Nil))))))))
