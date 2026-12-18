(namespace hashtrie.internal)
(def run-ops : (-> (TrieKeys Int) (List Int) (! [] Bool))
  (fn (ks xs)
    (match (fold
             (fn (acc x)
               (match acc
                 ((Pair ok (Pair t m))
                   (let ((k (bit-and x 15)))
                     (let ((t2
                             (if (> x 0)
                               (trie-put ks k x t)
                               (trie-remove ks k t)))
                           (m2 (if (> x 0) (map-put k x m) (map-remove k m))))
                       (Pair
                         (if ok
                           (if (valid ks t2)
                             (if (eq (trie-get ks k t2) (map-get k m2))
                               (eq (ht-size t2) (map-size m2))
                               false)
                             false)
                           false)
                         (Pair t2 m2)))))))
             (Pair true (Pair ht-empty map-empty))
             (take 40 xs))
      ((Pair ok (Pair t m)) (if ok (finally ks t m) false)))))
