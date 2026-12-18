(namespace json)
(def json-get : (-> String Json (! [] (Option Json)))
  (fn (key j)
    (match j
      ((JObj kvs)
        (fold (fn (acc p) (match p ((Pair k v) (if (eq k key) (Some v) acc))))
          (None)
          kvs))
      (_ (None)))))
