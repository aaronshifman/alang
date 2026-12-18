(namespace string.internal)
(def join-model
  (fn (sep parts)
    (match parts
      ((Nil) "")
      ((Cons p r)
        (match r
          ((Nil) p)
          ((Cons _ _)
            (string-append p (string-append sep (join-model sep r)))))))))
