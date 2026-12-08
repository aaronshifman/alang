(namespace regex.internal)
(def flag-i? : (-> (List (Pair Int Int)) (! [] Bool)) (fn (cs) (match cs ((Cons (Pair _ c) r) (if (eq c 40) (eq (map (fn (p) (match p ((Pair _ d) d))) (take 3 r)) (Cons 63 (Cons 105 (Cons 41 (Nil))))) false)) ((Nil) false))))
