(namespace http.internal)
(law leftmost-segment-decides
  (fn (w v first)
    (let ((a (word w)) (b (word v)))
      (eq
        (pick "GET"
          (string-append "/" (string-append a (string-append "/" b)))
          (two first
            (route-get (string-append "/" (string-append a "/:y")) (tag 1))
            (route-get (string-append "/:x/" b) (tag 2))))
        (Chose (at first 0) (Cons (Pair "y" b) (Nil)))))))
