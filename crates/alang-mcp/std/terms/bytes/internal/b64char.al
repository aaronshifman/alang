(namespace bytes.internal)
(def b64char : (-> Int (! [exn] String))
  (fn (k) (substring k (+ k 1) alphabet)))
