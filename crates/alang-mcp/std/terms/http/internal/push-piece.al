(namespace http.internal)
(def push-piece
  (fn (lvl x st)
    (match st
      ((Cons (Pair l y) r)
        (if (eq l lvl)
          (push-piece (+ lvl 1) (bytes-append y x) r)
          (Cons (Pair lvl x) st)))
      ((Nil) (Cons (Pair lvl x) st)))))
