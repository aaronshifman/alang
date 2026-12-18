(namespace json.internal)
(def pretty-arr : (-> String
                    String
                    (List Json)
                    (List String)
                    (! [exn] (List String)))
  (fn (step nl xs acc)
    (match xs
      ((Nil) acc)
      ((Cons x r)
        (pretty-arr step nl r (pretty step nl x (Cons nl (Cons "," acc))))))))
