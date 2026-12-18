(namespace json)
(def json-arr : (-> Json (! [] (Option (List Json))))
  (fn (j) (match j ((JArr xs) (Some xs)) (_ (None)))))
