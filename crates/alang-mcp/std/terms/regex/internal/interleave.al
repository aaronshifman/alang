(namespace regex.internal)
(def interleave : (-> (List String) (List String) (! [] String))
  (fn (parts seps)
    (match parts
      ((Nil) "")
      ((Cons p r)
        (match seps
          ((Nil) (join "" parts))
          ((Cons x rest)
            (string-append p (string-append x (interleave r rest)))))))))
