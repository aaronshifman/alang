(namespace json.internal)
(def pretty-model-arr : (-> String String (List Json) (! [exn] String))
  (fn (step pad xs)
    (match xs
      ((Nil) "")
      ((Cons x r)
        (string-append "\n"
          (string-append pad
            (string-append (pretty-model step pad x)
              (match r
                ((Nil) "")
                ((Cons _ _)
                  (string-append "," (pretty-model-arr step pad r)))))))))))
