(namespace json.internal)
(def array-depth-holds : (-> (-> String (! [exn] (Result Json JsonError)))
                           (! [exn] Bool))
  (fn (parse)
    (nests
      (Cons (Pair (nested parse 512 "[" "" "]") (None))
        (Cons
          (Pair (nested parse 513 "[" "" "]")
            (Some (JsonError 512 "nesting deeper than 512")))
          (Cons
            (Pair (nested parse 513 "[0," "1" "]")
              (Some (JsonError 1536 "nesting deeper than 512")))
            (Cons
              (Pair (nested parse 600 "[{\"k\": " "[]" "}]")
                (Some (JsonError 1792 "nesting deeper than 512")))
              (Nil))))))))
