(namespace list)
(law chunks-are-sized
  (fn (xs k)
    (let ((n (% k 5)) (cs (chunks n xs)))
      (if (eq (concat cs) xs) (chunk-sizes-ok (if (< n 1) 1 n) cs) false))))
