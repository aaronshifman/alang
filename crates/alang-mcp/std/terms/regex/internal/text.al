(namespace regex.internal)
(def text : (-> (List Int) (! [exn] String))
  (fn (cs) (from-chars (map int->char cs))))
