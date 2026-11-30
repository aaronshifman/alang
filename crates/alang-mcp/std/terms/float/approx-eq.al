(namespace float)
(def approx-eq : (-> Float Float Float Float (! [] Bool)) (fn (rel abs x y) (if (if (<=. x y) (<=. y x) false) true (if (if (is-finite x) (is-finite y) false) (let ((d (fabs (-. x y)))) (if (<=. d abs) true (<=. d (*. rel (float-max (fabs x) (fabs y)))))) false))))
