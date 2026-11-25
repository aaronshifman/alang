(namespace string)
(def string-find (fn (s needle) (if (eq needle "") (Some 0) (match (split s needle) ((Cons f (Cons _ _)) (Some (string-length f))) ((Cons _ (Nil)) (None)) ((Nil) (None))))))
