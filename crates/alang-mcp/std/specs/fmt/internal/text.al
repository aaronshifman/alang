(namespace fmt.internal)
(spec text : (-> (List Int) (! [exn] String))
  (prop digits
    (fn (xs) (let ((ds (gen-digits xs))) (eq (internal.ds (text ds)) ds))))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (text (Cons 0 (Cons 1 (Cons 9 (Nil))))) "019")
          (Cons (eq (text (Nil)) "") (Nil)))))))
