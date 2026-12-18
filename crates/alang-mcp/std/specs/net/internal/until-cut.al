(namespace net.internal)
(spec until-cut : (-> Bytes
                    Bytes
                    Int
                    Int
                    (! [exn] (Option (Result (Pair Bytes Bytes) Unit))))
  (prop boundary
    (fn (ns x ms)
      (let ((a (sample-no-nl ns))
            (d (bytes-append (sym x) #x"0a"))
            (c (sample ms)))
        (let ((b (bytes-append a (bytes-append d c))) (n (bytes-length a)))
          (if (eq (until-cut b d n 0) (Some (Ok (Pair a c))))
            (if (> n 0) (eq (until-cut b d (- n 1) 0) (Some (Err unit))) true)
            false)))))
  (prop examples
    (fn ()
      (all
        (fn (p)
          (match p
            ((Pair (Pair b (Pair m i)) r) (eq (until-cut b #x"0d0a" m i) r))))
        (Cons (Pair (Pair #x"" (Pair 0 0)) (None))
          (Cons (Pair (Pair #x"0d" (Pair 0 0)) (None))
            (Cons (Pair (Pair #x"610d" (Pair 0 0)) (Some (Err unit)))
              (Cons (Pair (Pair #x"610d" (Pair 1 0)) (None))
                (Cons (Pair (Pair #x"61610d" (Pair 1 0)) (Some (Err unit)))
                  (Cons
                    (Pair (Pair #x"610d0a62" (Pair 1 0))
                      (Some (Ok (Pair #x"61" #x"62"))))
                    (Cons (Pair (Pair #x"610d0a" (Pair 0 0)) (Some (Err unit)))
                      (Cons
                        (Pair (Pair #x"0d0a" (Pair 0 0))
                          (Some (Ok (Pair #x"" #x""))))
                        (Cons
                          (Pair (Pair #x"61610d0a" (Pair 2 1))
                            (Some (Ok (Pair #x"6161" #x""))))
                          (Cons
                            (Pair (Pair #x"0d0a" (Pair -1 0)) (Some (Err unit)))
                            (Cons
                              (Pair
                                (Pair #x"61620d" (Pair 4611686018427387903 0))
                                (None))
                              (Cons
                                (Pair
                                  (Pair #x"61620d0a63"
                                    (Pair 4611686018427387903 0))
                                  (Some (Ok (Pair #x"6162" #x"63"))))
                                (Nil))))))))))))))))
  (prop model
    (fn (ns x ms k)
      (let ((b (sample ns)) (d (bytes-append (sym x) (sample ms))))
        (let ((m (below k (+ 3 (bytes-length b)))))
          (eq (until-cut b d m 0)
            (match (split-until d b)
              ((Some (Pair a c))
                (if (<= (bytes-length a) m)
                  (Some (Ok (Pair a c)))
                  (Some (Err unit))))
              ((None)
                (if (>= (- (bytes-length b) (bytes-length d)) m)
                  (Some (Err unit))
                  (None)))))))))
  (prop negative
    (fn (b d k) (eq (until-cut b d (- -1 (below k 10)) 0) (Some (Err unit)))))
  (prop resumes
    (fn (ns x ms qs k)
      (let ((a (sample ns))
            (d (bytes-append (sym x) (sample ms)))
            (c (sample qs)))
        (let ((b (bytes-append a c))
              (m (below k 12))
              (i (- (bytes-length a) (- (bytes-length d) 1))))
          (match (split-until d a)
            ((Some _) true)
            ((None)
              (eq (until-cut b d m (if (< i 0) 0 i)) (until-cut b d m 0)))))))))
