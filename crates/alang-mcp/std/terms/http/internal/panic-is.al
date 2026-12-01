(namespace http.internal)
(def panic-is (fn (m r) (eq r (Err (Pair "eval.panic" m)))))
