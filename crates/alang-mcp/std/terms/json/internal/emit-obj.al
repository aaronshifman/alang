(namespace json.internal)
(def emit-obj : (-> (List (Pair String Json)) (List String) (! [exn] (List String))) (fn (kvs acc) (match kvs ((Nil) acc) ((Cons kv r) (emit-obj r (emit-kv ",\"" kv acc))))))
