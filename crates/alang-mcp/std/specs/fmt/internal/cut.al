(namespace fmt.internal)
(spec cut : (-> Char (List Char) (! [] (Pair (List Char) (List Char))))
  (prop absent
    (fn (c a)
      (let ((a2 (filter (fn (x) (not (eq x c))) a)))
        (eq (cut c a2) (Pair a2 (Nil))))))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (cut #\e (chars "1.5e-7")) (Pair (chars "1.5") (chars "-7")))
          (Cons
            (eq (cut #\. (chars "12.3.4")) (Pair (chars "12") (chars "3.4")))
            (Cons (eq (cut #\. (chars "12")) (Pair (chars "12") (Nil)))
              (Cons (eq (cut #\. (chars ".")) (Pair (Nil) (Nil)))
                (Cons (eq (cut #\. (Nil)) (Pair (Nil) (Nil))) (Nil)))))))))
  (prop splits
    (fn (c a b)
      (let ((a2 (filter (fn (x) (not (eq x c))) a)))
        (eq (cut c (append a2 (Cons c b))) (Pair a2 b))))))
