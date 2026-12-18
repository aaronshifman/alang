(namespace bytes.internal)
(def codes : (-> String (! [exn] (List Int)))
  (fn (s) (map char->int (chars s))))
