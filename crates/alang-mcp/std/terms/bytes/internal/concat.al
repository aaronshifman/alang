(namespace bytes.internal)
(def concat : (-> (List Bytes) (! [div] Bytes))
  (fn (bs)
    (match bs
      ((Nil) #x"")
      ((Cons a r) (match r ((Nil) a) ((Cons _ _) (concat (pairs bs))))))))
