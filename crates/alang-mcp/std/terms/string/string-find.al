(namespace string)
(def string-find (fn (needle s) (let ((nd (chars needle))) (match nd ((Nil) (Some 0)) ((Cons _ _) (find-from nd 0 (chars s)))))))
