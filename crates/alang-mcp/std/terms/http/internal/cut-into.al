(namespace http.internal)
(def cut-into
  (fn (b ns)
    (let ((k (bytes-length b)))
      (match ns
        ((Nil) (if (eq k 0) (Nil) (Cons b (Nil))))
        ((Cons n r)
          (let ((j (+ 1 (below n 9))))
            (if (>= j k)
              (if (eq k 0) (Nil) (Cons b (Nil)))
              (Cons (bytes-slice 0 j b) (cut-into (bytes-slice j k b) r)))))))))
