(namespace json.internal)
(def object-depth-holds : (-> (-> String (! [exn] (Result Json JsonError)))
                            (! [exn] Bool))
  (fn (parse)
    (nests
      (Cons (Pair (nested parse 512 "{\"a\":" "1" "}") (None))
        (Cons
          (Pair (nested parse 513 "{\"a\":" "1" "}")
            (Some (JsonError 2560 "nesting deeper than 512")))
          (Cons
            (Pair (nested parse 513 "{\"a\":0,\"b\":" "1" "}")
              (Some (JsonError 5632 "nesting deeper than 512")))
            (Nil)))))))
