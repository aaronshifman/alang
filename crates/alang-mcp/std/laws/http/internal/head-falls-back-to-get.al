(namespace http.internal)
(law head-falls-back-to-get
  (fn (w first)
    (let ((s (string-append "/" (word w))))
      (if (eq (pick "HEAD" s (routes (Cons (route-get s (tag 1)) (Nil))))
            (Chose 0 (Nil)))
        (eq
          (pick "HEAD"
            s
            (two first (route-get s (tag 1)) (route-head "/:x" (tag 2))))
          (Chose (at first 1) (Cons (Pair "x" (word w)) (Nil))))
        false))))
