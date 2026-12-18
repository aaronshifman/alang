(namespace json)
(spec json-arr : (-> Json (! [] (Option (List Json))))
  (prop arr (fn (xs) (eq (json-arr (JArr xs)) (Some xs))))
  (prop other (fn (j) (match j ((JArr _) true) (_ (eq (json-arr j) (None)))))))
