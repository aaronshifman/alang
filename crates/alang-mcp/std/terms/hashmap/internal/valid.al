(namespace hashmap.internal)
(def valid : (forall (k v) (-> (HashMap k v) (! [st exn div] Bool)))
  (fn (m)
    (match m
      ((HashMapOf ks _)
        (match (table m)
          ((TableOf live gone bits a)
            (let ((n (array-length a)) (is (range 0 (array-length a))))
              (if (if (>= bits 3) (eq n (shift-left bits 1)) false)
                (if (eq live
                      (length
                        (filter
                          (fn (i)
                            (match (array-get i a)
                              ((SlotFull _ _ _) true)
                              (_ false)))
                          is)))
                  (if (eq gone
                        (length
                          (filter
                            (fn (i)
                              (match (array-get i a)
                                ((SlotGone) true)
                                (_ false)))
                            is)))
                    (if (<= (* 4 (+ live gone)) (* 3 n))
                      (all
                        (fn (i)
                          (match (array-get i a)
                            ((SlotFull h x _)
                              (if (eq h (hash-with ks x))
                                (reachable a
                                  (- n 1)
                                  (shift-right-logical (- 63 bits) h)
                                  i)
                                false))
                            (_ true)))
                        is)
                      false)
                    false)
                  false)
                false))))))))
