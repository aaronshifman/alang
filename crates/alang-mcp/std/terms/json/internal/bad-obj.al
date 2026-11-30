(namespace json.internal)
(def bad-obj : (-> (List (Pair String Json)) (! [] (Option (List String)))) (fn (kvs) (match kvs ((Nil) (None)) ((Cons kv r) (match kv ((Pair k v) (match (bad-path v) ((Some p) (Some (Cons (string-append "." k) p))) ((None) (bad-obj r)))))))))
