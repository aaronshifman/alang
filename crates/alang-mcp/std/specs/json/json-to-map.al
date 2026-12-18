(namespace json)
(spec json-to-map : (-> Json (! [] (Option (Map String Json))))
  (prop agrees-with-get
    (fn (kvs k)
      (eq (option-bind (fn (m) (map-get k m)) (json-to-map (JObj kvs)))
        (json-get k (JObj kvs)))))
  (prop example
    (fn ()
      (eq
        (option-map map-to-list
          (json-to-map
            (JObj
              (Cons (Pair "b" (JInt 1))
                (Cons (Pair "a" (JNull)) (Cons (Pair "b" (JInt 2)) (Nil)))))))
        (Some (Cons (Pair "a" (JNull)) (Cons (Pair "b" (JInt 2)) (Nil)))))))
  (prop keys
    (fn (kvs)
      (eq (option-map map-keys (json-to-map (JObj kvs)))
        (Some (dedup (sort (map (fn (p) (match p ((Pair k _) k))) kvs)))))))
  (prop not-an-object
    (fn (j) (match j ((JObj _) true) (_ (eq (json-to-map j) (None)))))))
