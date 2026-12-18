(namespace json)
(def json-int : (-> Json (! [] (Option Int)))
  (fn (j) (match j ((JInt k) (Some k)) (_ (None)))))
