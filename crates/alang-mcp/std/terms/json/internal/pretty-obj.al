(namespace json.internal)
(def pretty-obj : (-> String
                    String
                    (List (Pair String Json))
                    (List String)
                    (! [exn] (List String)))
  (fn (step nl kvs acc)
    (match kvs
      ((Nil) acc)
      ((Cons kv r)
        (pretty-obj step
          nl
          r
          (pretty-kv step nl kv (Cons nl (Cons "," acc))))))))
