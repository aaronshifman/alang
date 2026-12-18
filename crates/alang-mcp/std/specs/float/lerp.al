(namespace float)
(spec lerp : (-> Float Float Float (! [] Float))
  (prop at-one (fn (a b) (eq (lerp a b 1.0) b)))
  (prop at-zero
    (fn (a b) (if (eq (lerp a b 0.0) a) (eq (lerp a b -0.0) a) false)))
  (prop difference-form (fn () (eq (lerp 0.1 3.0 0.1) 0.39)))
  (prop extrapolates
    (fn () (if (eq (lerp 2.0 4.0 -1.0) 0.0) (eq (lerp 2.0 4.0 2.0) 6.0) false)))
  (prop large
    (fn ()
      (all
        (fn (p)
          (match p ((Pair (Pair (Pair a b) t) want) (eq (lerp a b t) want))))
        (Cons
          (Pair (Pair (Pair -1.7976931348623157e308 1.7976931348623157e308) 0.5)
            0.0)
          (Cons (Pair (Pair (Pair #inf #inf) 0.5) #inf)
            (Cons (Pair (Pair (Pair #inf #inf) 2.0) #inf)
              (Cons (Pair (Pair (Pair -0.0 0.0) 0.5) -0.0) (Nil))))))))
  (prop midpoint
    (fn ()
      (if (eq (lerp 2.0 4.0 0.5) 3.0)
        (if (eq (lerp 2.0 4.0 0.25) 2.5) (eq (lerp 4.0 2.0 0.25) 3.5) false)
        false)))
  (prop within
    (fn (a b t0)
      (if (if (is-finite a) (if (is-finite b) (is-finite t0) false) false)
        (let ((t (to-unit t0))
              (lo (float-min a b))
              (hi (float-max a b))
              (tol
                (*. 4.0 (*. float-epsilon (+. (float-abs a) (float-abs b))))))
          (let ((r (lerp a b t)))
            (if (<=. (-. lo tol) r) (<=. r (+. hi tol)) false)))
        true))))
