(namespace json.internal)
(def pretty-model : (-> String String Json (! [exn] String))
  (fn (step pad j)
    (match j
      ((JArr xs)
        (match xs
          ((Nil) "[]")
          ((Cons _ _)
            (string-append "["
              (string-append (pretty-model-arr step (string-append pad step) xs)
                (string-append "\n" (string-append pad "]")))))))
      ((JObj kvs)
        (match kvs
          ((Nil) "{}")
          ((Cons _ _)
            (string-append "{"
              (string-append
                (pretty-model-obj step (string-append pad step) kvs)
                (string-append "\n" (string-append pad "}")))))))
      (_ (print-model j)))))
