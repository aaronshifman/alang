(namespace json)
(def json-obj : (-> Json (! [] (Option (List (Pair String Json)))))
  (fn (j) (match j ((JObj kvs) (Some kvs)) (_ (None)))))
