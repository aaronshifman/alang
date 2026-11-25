(namespace string)
(def split (fn (s sep) (let ((sc (chars sep))) (match sc ((Nil) (Cons s (Nil))) ((Cons _ _) (split-go s sc (string-length sep) 0 0 (chars s)))))))
