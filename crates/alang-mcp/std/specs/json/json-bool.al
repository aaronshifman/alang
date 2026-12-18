(namespace json)
(spec json-bool : (-> Json (! [] (Option Bool)))
  (prop bool (fn (b) (eq (json-bool (JBool b)) (Some b))))
  (prop other
    (fn (j) (match j ((JBool _) true) (_ (eq (json-bool j) (None)))))))
