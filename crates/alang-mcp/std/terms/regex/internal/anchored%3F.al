(namespace regex.internal)
(def anchored? : (-> Ast (! [] Bool))
  (fn (a)
    (match a
      ((AAssert k) (eq k 0))
      ((ACat xs) (match xs ((Cons x _) (anchored? x)) ((Nil) false)))
      ((AGroup _ x) (anchored? x))
      (_ false))))
