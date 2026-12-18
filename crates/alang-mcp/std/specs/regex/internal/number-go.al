(namespace regex.internal)
(spec number-go : (-> (List (Pair Int Int))
                    Int
                    (! [] (Pair Int (List (Pair Int Int)))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (eq (number-go (scalars "2") 4) (Pair 42 (Nil)))
          (Cons (eq (number-go (scalars "9") 99999) (Pair 999999 (Nil)))
            (Cons (eq (number-go (scalars "0") 100000) (Pair 1000001 (Nil)))
              (Cons
                (eq (number-go (scalars "99999999999999999999999") 0)
                  (Pair 1000001 (Nil)))
                (Cons
                  (eq (number-go (scalars "07}") 0) (Pair 7 (tail-of "07}" 2)))
                  (Cons (eq (number-go (scalars "x") 5) (Pair 5 (scalars "x")))
                    (Cons (eq (number-go (Nil) 5) (Pair 5 (Nil)))
                      (Nil)))))))))))
  (prop reads
    (fn (k s)
      (let ((v (abs (% k 100000)))
            (cs (scalars (string-append (show v) (string-append "x" s)))))
        (eq (number-go cs 0) (Pair v (drop (string-length (show v)) cs)))))))
