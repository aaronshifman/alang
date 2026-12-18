(namespace json)
(spec json-str : (-> Json (! [] (Option String)))
  (prop other (fn (j) (match j ((JStr _) true) (_ (eq (json-str j) (None))))))
  (prop str (fn (s) (eq (json-str (JStr s)) (Some s)))))
