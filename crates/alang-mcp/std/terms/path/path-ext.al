(namespace path)
(def path-ext : (-> String (! [exn] (Option String))) (fn (s) (match (reverse (split "." (path-name s))) ((Cons x before) (if (eq x "") (None) (match before ((Nil) (None)) ((Cons "" (Nil)) (None)) (_ (Some x))))) ((Nil) (None)))))
