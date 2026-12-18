(namespace fmt.internal)
(def text : (-> (List Int) (! [exn] String))
  (fn (ds) (from-chars (map (fn (d) (int->char (+ d 48))) ds))))
