(namespace http.internal)
(spec redirect-status? : (-> Int (! [] Bool))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair c want) (eq (redirect-status? c) want))))
        (Cons (Pair 301 true)
          (Cons (Pair 302 true)
            (Cons (Pair 303 true)
              (Cons (Pair 307 true)
                (Cons (Pair 308 true)
                  (Cons (Pair 300 false)
                    (Cons (Pair 304 false)
                      (Cons (Pair 305 false)
                        (Cons (Pair 306 false)
                          (Cons (Pair 309 false)
                            (Cons (Pair 200 false)
                              (Cons (Pair 0 false)
                                (Cons (Pair -301 false) (Nil)))))))))))))))))
  (prop model
    (fn (n)
      (let ((c (below n 400)))
        (eq (redirect-status? c)
          (if (< c 301)
            false
            (if (> c 308)
              false
              (not
                (any (fn (x) (eq x c))
                  (Cons 304 (Cons 305 (Cons 306 (Nil)))))))))))))
