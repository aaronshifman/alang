(namespace json)
(def json-at : (-> Int Json (! [] (Option Json)))
  (fn (i j) (match j ((JArr xs) (nth i xs)) (_ (None)))))
