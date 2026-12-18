(namespace json.internal)
(def emit-arr : (-> (List Json) (List String) (! [exn] (List String)))
  (fn (xs acc)
    (match xs ((Nil) acc) ((Cons x r) (emit-arr r (emit x (Cons "," acc)))))))
