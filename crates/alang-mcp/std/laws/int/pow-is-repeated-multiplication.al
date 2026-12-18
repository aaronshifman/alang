(namespace int)
(law pow-is-repeated-multiplication
  (fn (b n)
    (let ((k (exponent n)))
      (if (< k 200) (eq (pow b k) (Some (pow-model b k))) true))))
