(namespace string.internal)
(spec pairs : (-> String (List String) (! [] (List String)))
  (prop example
    (fn ()
      (eq (pairs "," (Cons "a" (Cons "b" (Cons "c" (Nil)))))
        (Cons "a,b" (Cons "c" (Nil))))))
  (prop half
    (fn (sep xs)
      (let ((n (length xs)) (m (length (pairs sep xs))))
        (if (eq (* 2 m) n) true (eq (- (* 2 m) 1) n)))))
  (prop joins-alike
    (fn (sep xs) (eq (join-model sep (pairs sep xs)) (join-model sep xs)))))
