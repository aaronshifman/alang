(namespace regex.internal)
(def no-pcs : (-> Int (! [exn] (Tree Int)))
  (fn (size) (match (build 0 (/ (+ size 61) 62) 0 (Nil)) ((Pair t _) t))))
