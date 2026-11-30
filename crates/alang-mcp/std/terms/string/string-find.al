(namespace string)
(def string-find : (-> String String (! [exn] (Option Int))) (fn (needle s) (let ((nd (chars needle))) (match nd ((Nil) (Some 0)) ((Cons _ _) (find-from nd 0 (chars s)))))))
