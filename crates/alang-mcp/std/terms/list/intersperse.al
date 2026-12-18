(namespace list)
(def intersperse : (forall (a) (-> a (List a) (! [] (List a))))
  (fn (sep xs)
    (match xs
      ((Nil) (Nil))
      ((Cons x r)
        (match r
          ((Nil) xs)
          ((Cons _ _) (Cons x (Cons sep (intersperse sep r)))))))))
