(namespace string)
(law split-is-model
  (fn (a sep b)
    (let ((s
            (string-append a
              (string-append sep (string-append a (string-append sep b))))))
      (if (eq (split sep s) (split-model s sep))
        (if (eq (split "--" "é--λ---中") (Cons "é" (Cons "λ" (Cons "-中" (Nil)))))
          (if (eq (split "aa" "aaaa") (Cons "" (Cons "" (Cons "" (Nil)))))
            (eq (split "," ",a,,é,")
              (Cons "" (Cons "a" (Cons "" (Cons "é" (Cons "" (Nil)))))))
            false)
          false)
        false))))
