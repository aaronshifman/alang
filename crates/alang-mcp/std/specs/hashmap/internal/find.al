(namespace hashmap.internal)
(spec find : (forall (k v)
               (-> (Keys k)
                 (Array (HashSlot k v))
                 Int
                 Int
                 k
                 Int
                 (! [st exn div] Int)))
  (prop examples
    (fn ()
      (let ((ks (KeysOf (fn (x) (* x 2812876173790338467)) (fn (a b) true)))
            (ls (KeysOf (fn (x) 0) (fn (a b) (<= a b)))))
        (let ((m (new-with ks)) (n (new-with ls)))
          (let ((done (hm-put 1 10 m)))
            (let ((done (hm-put 2 20 m)))
              (let ((done (hm-put 3 30 m)))
                (let ((done (hm-remove 2 m)))
                  (let ((done (hm-put 5 50 n)))
                    (let ((done (hm-put 3 30 n)))
                      (let ((done (hm-put 7 70 n)))
                        (if (eq (hm-to-sorted-list m)
                              (Cons (Pair 1 10) (Cons (Pair 3 30) (Nil))))
                          (if (eq (hm-to-sorted-list n)
                                (Cons (Pair 5 30) (Cons (Pair 7 70) (Nil))))
                            (match (table m)
                              ((TableOf _ _ bits a)
                                (let ((h3 (hash-with ks 3))
                                      (h4 (hash-with ks 4))
                                      (mask (- (array-length a) 1)))
                                  (if (eq
                                        (find ks
                                          a
                                          mask
                                          h3
                                          3
                                          (shift-right-logical (- 63 bits) h3))
                                        2)
                                    (eq
                                      (find ks
                                        a
                                        mask
                                        h4
                                        4
                                        (shift-right-logical (- 63 bits) h4))
                                      -1)
                                    false))))
                            false)
                          false))))))))))))
  (prop finds
    (fn (kvs k)
      (let ((kvs (small kvs)) (k (% k 5)))
        (let ((m (hm-from-list kvs)))
          (match (table m)
            ((TableOf _ _ bits a)
              (let ((h (hash-with keys k)))
                (let ((i
                        (find keys
                          a
                          (- (array-length a) 1)
                          h
                          k
                          (shift-right-logical (- 63 bits) h))))
                  (match (map-get k (map-from-list kvs))
                    ((None) (eq i -1))
                    ((Some v)
                      (match (array-get i a)
                        ((SlotFull _ k2 v2) (if (eq k2 k) (eq v2 v) false))
                        (_ false)))))))))))))
