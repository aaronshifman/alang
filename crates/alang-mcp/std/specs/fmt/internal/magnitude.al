(namespace fmt.internal)
(spec magnitude : (-> Int (! [exn] String))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (magnitude 42) "42")
          (Cons (eq (magnitude -42) "42")
            (Cons (eq (magnitude 0) "0")
              (Cons (eq (magnitude -4611686018427387904) "4611686018427387904")
                (Nil))))))))
  (prop signed
    (fn (n) (eq (string-append (if (< n 0) "-" "") (magnitude n)) (show n)))))
