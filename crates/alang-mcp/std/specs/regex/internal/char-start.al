(namespace regex.internal)
(spec char-start : (-> Bytes Int (! [exn div] Int))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (map (fn (j) (char-start (string->bytes "aé€") j)) (range 0 6))
            (Cons 0 (Cons 1 (Cons 1 (Cons 3 (Cons 3 (Cons 3 (Nil))))))))
          (Cons (eq (char-start (string->bytes "ab") -1) 0)
            (Cons (eq (char-start (string->bytes "") 0) 0) (Nil)))))))
  (prop starts
    (fn (a x k)
      (let ((v (gen-scalar x))
            (s (string-append a (text-of v)))
            (n (string-length a)))
        (eq (char-start (string->bytes s) (+ n (abs (% k (width v))))) n)))))
