(namespace regex.internal)
(def gen-pattern : (-> Int Bool (List Int) (! [exn] String))
  (fn (fuel strict xs)
    (match (gen-ast fuel strict xs) ((Pair a _) (print-ast a)))))
