(namespace http.internal)
(spec cut-line : (-> Bytes
                   Int
                   Int
                   (! [exn] (Option (Result (Pair Bytes Bytes) Unit))))
  (prop examples
    (fn ()
      (all
        (fn (p)
          (match p
            ((Pair (Pair b (Pair i room)) r) (eq (cut-line b i room) r))))
        (Cons (Pair (Pair #x"" (Pair 0 1)) (None))
          (Cons (Pair (Pair #x"" (Pair 0 0)) (Some (Err unit)))
            (Cons (Pair (Pair #x"61" (Pair 0 2)) (None))
              (Cons (Pair (Pair #x"61" (Pair 0 1)) (Some (Err unit)))
                (Cons
                  (Pair (Pair #x"610a62" (Pair 0 2))
                    (Some (Ok (Pair #x"61" #x"62"))))
                  (Cons (Pair (Pair #x"610a62" (Pair 0 1)) (Some (Err unit)))
                    (Cons
                      (Pair (Pair #x"610d0a62" (Pair 0 3))
                        (Some (Ok (Pair #x"61" #x"62"))))
                      (Cons
                        (Pair (Pair #x"0d0d0a" (Pair 1 9))
                          (Some (Ok (Pair #x"0d" #x""))))
                        (Cons
                          (Pair (Pair #x"0a" (Pair 0 1))
                            (Some (Ok (Pair #x"" #x""))))
                          (Cons
                            (Pair (Pair #x"0d0a" (Pair 0 9))
                              (Some (Ok (Pair #x"" #x""))))
                            (Cons
                              (Pair (Pair #x"0a0a" (Pair 1 9))
                                (Some (Ok (Pair #x"0a" #x""))))
                              (Cons (Pair (Pair #x"610d" (Pair 0 3)) (None))
                                (Nil))))))))))))))))
  (prop model
    (fn (ns k j)
      (let ((b (sample ns)))
        (let ((room (below k (+ 3 (bytes-length b))))
              (i
                (below j
                  (+ 1 (unwrap-or (bytes-length b) (index-model b 10 0))))))
          (eq (cut-line b i room)
            (match (index-model b 10 0)
              ((Some e)
                (if (> (+ e 1) room)
                  (Some (Err unit))
                  (Some
                    (Ok
                      (Pair (drop-cr (bytes-slice 0 e b))
                        (bytes-slice (+ e 1) (bytes-length b) b))))))
              ((None)
                (if (>= (bytes-length b) room) (Some (Err unit)) (None)))))))))
  (prop resumes
    (fn (ns ms k)
      (let ((a (sample-no-nl ns)) (c (sample ms)))
        (let ((b (bytes-append a c)) (room (below k 20)))
          (eq (cut-line b (bytes-length a) room) (cut-line b 0 room)))))))
