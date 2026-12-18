(namespace net.internal)
(spec line-cut : (-> Bytes
                   Int
                   Int
                   (! [exn] (Option (Result (Pair Bytes Bytes) Unit))))
  (prop boundary
    (fn (ns ms)
      (let ((l (sample-no-nl ns)) (r (sample ms)))
        (let ((b (bytes-append l (bytes-append #x"0d0a" r)))
              (n (bytes-length l)))
          (if (eq (line-cut b n 0) (Some (Ok (Pair l r))))
            (if (> n 0) (eq (line-cut b (- n 1) 0) (Some (Err unit))) true)
            false)))))
  (prop examples
    (fn ()
      (all
        (fn (p)
          (match p ((Pair (Pair b (Pair m i)) r) (eq (line-cut b m i) r))))
        (Cons (Pair (Pair #x"" (Pair 0 0)) (None))
          (Cons (Pair (Pair #x"61" (Pair 0 0)) (None))
            (Cons (Pair (Pair #x"6161" (Pair 0 0)) (Some (Err unit)))
              (Cons (Pair (Pair #x"610d" (Pair 1 0)) (None))
                (Cons
                  (Pair (Pair #x"610d0a" (Pair 1 0))
                    (Some (Ok (Pair #x"61" #x""))))
                  (Cons (Pair (Pair #x"610a" (Pair 0 0)) (Some (Err unit)))
                    (Cons
                      (Pair (Pair #x"0a62" (Pair 0 0))
                        (Some (Ok (Pair #x"" #x"62"))))
                      (Cons
                        (Pair (Pair #x"61610a" (Pair 2 2))
                          (Some (Ok (Pair #x"6161" #x""))))
                        (Cons
                          (Pair (Pair #x"0d0d0a" (Pair 1 1))
                            (Some (Ok (Pair #x"0d" #x""))))
                          (Cons
                            (Pair (Pair #x"616161" (Pair 1 0))
                              (Some (Err unit)))
                            (Cons
                              (Pair (Pair #x"0a" (Pair -1 0)) (Some (Err unit)))
                              (Cons
                                (Pair
                                  (Pair #x"61620d" (Pair 4611686018427387903 0))
                                  (None))
                                (Cons
                                  (Pair
                                    (Pair #x"61620d0a63"
                                      (Pair 4611686018427387903 0))
                                    (Some (Ok (Pair #x"6162" #x"63"))))
                                  (Nil)))))))))))))))))
  (prop model
    (fn (ns k)
      (let ((b (sample ns)))
        (let ((m (below k (+ 3 (bytes-length b)))))
          (eq (line-cut b m 0)
            (match (split-line b)
              ((Some (Pair l r))
                (if (<= (bytes-length l) m)
                  (Some (Ok (Pair l r)))
                  (Some (Err unit))))
              ((None)
                (if (> (- (bytes-length b) 1) m)
                  (Some (Err unit))
                  (None)))))))))
  (prop negative
    (fn (b k) (eq (line-cut b (- -1 (below k 10)) 0) (Some (Err unit)))))
  (prop resumes
    (fn (ns ms k)
      (let ((a (sample-no-nl ns)) (c (sample ms)))
        (let ((b (bytes-append a c)) (m (below k 12)))
          (eq (line-cut b m (bytes-length a)) (line-cut b m 0)))))))
