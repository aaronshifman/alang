(namespace http.internal)
(def cut-into (fn (b ns) (let ((k (bytes-length b))) (match ns ((Nil) (if (eq k 0) (Nil) (Cons b (Nil)))) ((Cons n r) (let ((j (+ 1 (below n 9)))) (if (>= j k) (if (eq k 0) (Nil) (Cons b (Nil))) (Cons (bytes-slice b 0 j) (cut-into (bytes-slice b j k) r)))))))))
