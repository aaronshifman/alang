(namespace string.internal)
(def concat : (-> String (List String) (! [div] String))
  (fn (sep xs)
    (match xs
      ((Nil) "")
      ((Cons a r)
        (match r ((Nil) a) ((Cons _ _) (concat sep (pairs sep xs))))))))
