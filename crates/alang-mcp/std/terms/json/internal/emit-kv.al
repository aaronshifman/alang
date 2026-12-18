(namespace json.internal)
(def emit-kv : (-> String
                 (Pair String Json)
                 (List String)
                 (! [exn] (List String)))
  (fn (lead kv acc) (match kv ((Pair k v) (emit v (quoted lead k "\":" acc))))))
