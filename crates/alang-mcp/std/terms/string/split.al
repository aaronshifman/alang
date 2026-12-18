(namespace string)
(def split : (-> String String (! [exn] (List String)))
  (fn (sep s)
    (let ((sc (chars sep)))
      (match sc
        ((Nil) (Cons s (Nil)))
        ((Cons _ _) (split-go s sc (string-length sep) 0 0 (chars s)))))))
