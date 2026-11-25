(namespace path.internal)
(def drop-empty (fn (xs) (match xs ((Cons "" r) (drop-empty r)) (_ xs))))
