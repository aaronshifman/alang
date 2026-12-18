(namespace json.internal)
(def print-model-obj : (-> (List (Pair String Json)) (! [exn] String))
  (fn (kvs)
    (match kvs
      ((Nil) "")
      ((Cons kv r)
        (match kv
          ((Pair k v)
            (string-append (quote-model k)
              (string-append ":"
                (string-append (print-model v)
                  (match r
                    ((Nil) "")
                    ((Cons _ _)
                      (string-append "," (print-model-obj r)))))))))))))
