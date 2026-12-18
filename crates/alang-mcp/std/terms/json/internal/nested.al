(namespace json.internal)
(def nested : (-> (-> String (! [exn] (Result Json JsonError)))
                Int
                String
                String
                String
                (! [exn] (Result Json JsonError)))
  (fn (parse d open mid close)
    (parse
      (string-append (repeat d open) (string-append mid (repeat d close))))))
