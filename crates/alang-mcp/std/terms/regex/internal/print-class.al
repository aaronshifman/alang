(namespace regex.internal)
(def print-class : (-> Bool (List (Pair Int Int)) (! [exn] String))
  (fn (neg rs)
    (match rs
      ((Cons (Pair a _) (Nil))
        (if (not (eq rs (Cons (Pair a a) (Nil))))
          (bracket neg rs)
          (if (not neg) (class-char a) (if (eq a 10) "." (bracket neg rs)))))
      (_ (bracket neg rs)))))
