(namespace fmt.internal)
(def fill-model : (-> (List String) (List String) (! [] String))
  (fn (ps args)
    (match ps
      ((Nil) "")
      ((Cons p r)
        (match args
          ((Nil) (join "" ps))
          ((Cons a rest)
            (string-append p (string-append a (fill-model r rest)))))))))
