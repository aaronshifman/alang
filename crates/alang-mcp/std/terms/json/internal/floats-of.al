(namespace json.internal)
(def floats-of : (-> (List Json) (! [] (List Float)))
  (fn (xs)
    (match xs ((Nil) (Nil)) ((Cons x r) (append (floats x) (floats-of r))))))
