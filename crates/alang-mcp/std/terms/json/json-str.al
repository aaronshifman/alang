(namespace json)
(def json-str : (-> Json (! [] (Option String)))
  (fn (j) (match j ((JStr s) (Some s)) (_ (None)))))
