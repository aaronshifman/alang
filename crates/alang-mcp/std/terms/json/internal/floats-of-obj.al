(namespace json.internal)
(def floats-of-obj : (-> (List (Pair String Json)) (! [] (List Float)))
  (fn (kvs)
    (match kvs
      ((Nil) (Nil))
      ((Cons kv r)
        (match kv ((Pair _ v) (append (floats v) (floats-of-obj r))))))))
