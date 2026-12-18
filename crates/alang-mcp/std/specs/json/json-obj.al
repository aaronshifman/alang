(namespace json)
(spec json-obj : (-> Json (! [] (Option (List (Pair String Json)))))
  (prop obj (fn (kvs) (eq (json-obj (JObj kvs)) (Some kvs))))
  (prop other (fn (j) (match j ((JObj _) true) (_ (eq (json-obj j) (None)))))))
