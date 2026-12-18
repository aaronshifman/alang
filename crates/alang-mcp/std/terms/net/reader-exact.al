(namespace net)
(def reader-exact : (-> Int
                      Reader
                      (! [io st exn div] (Result (Option Bytes) NetError)))
  (fn (n r)
    (if (< n 0)
      (Ok (None))
      (match r
        ((NetReader s buf)
          (let ((b0 (ref-get buf)))
            (match (gather s (- n (bytes-length b0)) (Nil))
              ((Pair res acc)
                (let ((b (internal.join (Cons b0 (reverse acc)))))
                  (let ((u (ref-set! b buf)))
                    (match res
                      ((Err e) (Err e))
                      ((Ok false) (Ok (None)))
                      ((Ok true)
                        (match (take-exact n b)
                          ((Some (Pair x rest))
                            (let ((v (ref-set! rest buf))) (Ok (Some x))))
                          ((None) (Ok (None))))))))))))))))
