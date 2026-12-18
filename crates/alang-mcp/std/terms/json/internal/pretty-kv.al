(namespace json.internal)
(def pretty-kv : (-> String
                   String
                   (Pair String Json)
                   (List String)
                   (! [exn] (List String)))
  (fn (step nl kv acc)
    (match kv ((Pair k v) (pretty step nl v (quoted "\"" k "\": " acc))))))
