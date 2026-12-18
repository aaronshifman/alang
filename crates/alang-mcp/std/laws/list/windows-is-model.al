(namespace list)
(law windows-is-model
  (fn (xs k) (let ((n (% k 6))) (eq (windows n xs) (windows-model n xs)))))
