(namespace json.internal)
(def round-trips : (-> (-> String (! [exn] (Result Json JsonError)))
                     Int
                     Json
                     (! [exn] Bool))
  (fn (parse w j)
    (match (json-pretty w j)
      ((Ok t) (eq (parse t) (Ok j)))
      ((Err _) (not (finite? j))))))
