(namespace json)
(def json-bool : (-> Json (! [] (Option Bool)))
  (fn (j) (match j ((JBool b) (Some b)) (_ (None)))))
