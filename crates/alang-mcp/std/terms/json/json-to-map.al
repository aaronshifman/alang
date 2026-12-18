(namespace json)
(def json-to-map : (-> Json (! [] (Option (Map String Json))))
  (fn (j) (match j ((JObj kvs) (Some (map-from-list kvs))) (_ (None)))))
