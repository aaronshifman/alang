(namespace string)
(spec from-int : (-> Int (! [] String)) (prop examples (fn () (if (eq (from-int 0) "0") (if (eq (from-int -42) "-42") (eq (from-int int-min) "-4611686018427387904") false) false))) (prop is-show (fn (n) (eq (from-int n) (show n)))))
