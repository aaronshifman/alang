(namespace http.internal)
(def panicked?
  (fn (r) (match r ((Err (Pair c _)) (eq c "eval.panic")) (_ false))))
