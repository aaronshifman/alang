(namespace regex.internal)
(def flag-i? : (-> (List (Pair Int Int)) (! [] Bool)) (fn (cs) (eq (map (fn (p) (match p ((Pair _ c) c))) (take 4 cs)) (Cons 40 (Cons 63 (Cons 105 (Cons 41 (Nil))))))))
