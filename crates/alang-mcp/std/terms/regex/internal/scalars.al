(namespace regex.internal)
(def scalars : (-> String (! [exn] (List (Pair Int Int))))
  (fn (s) (scalars-from s (string-length s) 0)))
