(namespace srt)
(use std.list)
(spec isort : (-> (List Int) (List Int))
  (prop ordered
    (fn (xs)
      (letrec ((ok (fn (ys)
                     (match ys
                       ((Cons a (Cons b r)) (if (<= a b) (ok (Cons b r)) false))
                       (_ true)))))
        (ok (isort xs)))))
  (prop same-elements
    (fn (xs) (eq (isort xs) (sort xs)))))
