(namespace string.internal)
(def concat : (-> (List String) (! [div] String)) (fn (xs) (match xs ((Nil) "") ((Cons a r) (match r ((Nil) a) ((Cons _ _) (concat (pairs xs))))))))
