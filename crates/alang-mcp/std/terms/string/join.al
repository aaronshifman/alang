(namespace string)
(def join (fn (parts sep) (match parts ((Nil) "") ((Cons p r) (match r ((Nil) p) ((Cons _ _) (string-append p (string-append sep (join r sep)))))))))
