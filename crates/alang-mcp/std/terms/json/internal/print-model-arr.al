(namespace json.internal)
(def print-model-arr : (-> (List Json) (! [exn] String))
  (fn (xs)
    (match xs
      ((Nil) "")
      ((Cons x r)
        (string-append (print-model x)
          (match r
            ((Nil) "")
            ((Cons _ _) (string-append "," (print-model-arr r)))))))))
