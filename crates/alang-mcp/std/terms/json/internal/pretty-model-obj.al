(namespace json.internal)
(def pretty-model-obj : (-> String
                          String
                          (List (Pair String Json))
                          (! [exn] String))
  (fn (step pad kvs)
    (match kvs
      ((Nil) "")
      ((Cons kv r)
        (match kv
          ((Pair k v)
            (string-append "\n"
              (string-append pad
                (string-append (quote-model k)
                  (string-append ": "
                    (string-append (pretty-model step pad v)
                      (match r
                        ((Nil) "")
                        ((Cons _ _)
                          (string-append ","
                            (pretty-model-obj step pad r)))))))))))))))
