(namespace json.internal)
(def from-codes : (-> (List Int) (! [exn] String))
  (fn (cs) (from-chars (map int->char cs))))
