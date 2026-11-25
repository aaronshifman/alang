(namespace path)
(def path-name (fn (s) (match (rev-parts s) ((Nil) "") ((Cons n _) n))))
