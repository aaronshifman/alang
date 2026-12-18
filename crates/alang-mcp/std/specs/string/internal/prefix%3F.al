(namespace string.internal)
(spec prefix? : (forall (a) (-> (List a) (List a) (! [] Bool)))
  (prop examples
    (fn ()
      (if (prefix? (Nil) (Cons 1 (Nil)))
        (if (prefix? (Cons 1 (Nil)) (Nil))
          false
          (not (prefix? (Cons 1 (Cons 2 (Nil))) (Cons 1 (Cons 3 (Nil))))))
        false)))
  (prop is-take (fn (p xs) (eq (prefix? p xs) (eq (take (length p) xs) p))))
  (prop of-append (fn (p ys) (prefix? p (append p ys)))))
