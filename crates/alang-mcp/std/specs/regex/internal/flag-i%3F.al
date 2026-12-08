(namespace regex.internal)
(spec flag-i? : (-> (List (Pair Int Int)) (! [] Bool)) (prop examples (fn () (list.all (fn (b) b) (Cons (flag-i? (scalars "(?i)x")) (Cons (flag-i? (scalars "(?i)")) (Cons (not (flag-i? (scalars "(?i"))) (Cons (not (flag-i? (scalars "(?:)"))) (Cons (not (flag-i? (scalars "(?ix)"))) (Cons (not (flag-i? (scalars "x?i)"))) (Cons (not (flag-i? (Nil))) (Nil))))))))))))
