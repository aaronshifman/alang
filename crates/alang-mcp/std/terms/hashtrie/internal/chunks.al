(namespace hashtrie.internal)
(def chunks : (-> Int (List Int) (! [] (List Int)))
  (fn (h ms)
    (match ms
      ((Nil) (Nil))
      ((Cons _ rest) (Cons (chunk h ms) (chunks h rest))))))
