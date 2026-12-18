(namespace int.internal)
(def pow-up
  (fn (n p bp)
    (match (if (<= p (- n p)) (pow-up n (+ p p) (* bp bp)) (Pair n 1))
      ((Pair r acc) (if (>= r p) (Pair (- r p) (* acc bp)) (Pair r acc))))))
