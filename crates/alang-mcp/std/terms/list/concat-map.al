(namespace list)
(def concat-map : (forall (a b e)
                    (-> (-> a (! e (List b))) (List a) (! e (List b))))
  (fn (f xs)
    (match xs
      ((Nil) (Nil))
      ((Cons x r) (let ((ys (f x))) (append ys (concat-map f r)))))))
