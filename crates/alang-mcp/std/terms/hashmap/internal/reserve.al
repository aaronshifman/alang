(namespace hashmap.internal)
(def reserve : (forall (k v)
                 (-> (HashTable k v) (! [st exn div] (HashTable k v))))
  (fn (t)
    (match t
      ((TableOf live gone bits a)
        (let ((cap (shift-left bits 1)))
          (if (<= (* 4 (+ live (+ gone 1))) (* 3 cap))
            t
            (rebuild (if (> (* 2 (+ live 1)) cap) (+ bits 1) bits) a live)))))))
