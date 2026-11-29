(namespace string)
(def join (fn (sep parts) (match parts ((Nil) "") ((Cons p r) (match r ((Nil) p) ((Cons _ _) (string-append p (string-append sep (join sep r)))))))))
