(namespace list)
(def zip-with : (forall (a b c e)
                  (-> (-> a b (! e c)) (List a) (List b) (! e (List c))))
  (fn (f xs ys)
    (match xs
      ((Nil) (Nil))
      ((Cons x r)
        (match ys
          ((Nil) (Nil))
          ((Cons y s) (let ((z (f x y))) (Cons z (zip-with f r s)))))))))
