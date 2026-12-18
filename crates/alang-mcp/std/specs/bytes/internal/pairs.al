(namespace bytes.internal)
(spec pairs : (-> (List Bytes) (! [] (List Bytes)))
  (prop concats-alike
    (fn (bs) (eq (concat-model (pairs bs)) (concat-model bs))))
  (prop example
    (fn ()
      (eq (pairs (Cons #x"01" (Cons #x"02" (Cons #x"03" (Nil)))))
        (Cons #x"0102" (Cons #x"03" (Nil))))))
  (prop half
    (fn (bs)
      (let ((n (length bs)) (m (length (pairs bs))))
        (if (eq (* 2 m) n) true (eq (- (* 2 m) 1) n))))))
