(namespace hashtrie)
(law ht-keeps-stored-keys
  (fn (xs)
    (let ((t (fold (fn (t x) (trie-put coarse x x t)) ht-empty xs))
          (m
            (fold
              (fn (m x)
                (map-update
                  (fn (o)
                    (match o
                      ((None) (Some (Pair x x)))
                      ((Some (Pair k _)) (Some (Pair k x)))))
                  (bit-and x 3)
                  m))
              map-empty
              xs)))
      (if (valid coarse t)
        (eq (sort (ht-to-list t)) (sort (map-values m)))
        false))))
