(namespace path)
(def path-name : (-> String (! [exn] String))
  (fn (s) (match (rev-parts s) ((Nil) "") ((Cons n _) n))))
