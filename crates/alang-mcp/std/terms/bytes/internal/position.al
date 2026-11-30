(namespace bytes.internal)
(def position : (-> Int Int (List Int) (! [] Int)) (fn (none c xs) (match (find (fn (p) (match p ((Pair _ x) (eq x c)))) (enumerate xs)) ((Some (Pair i _)) i) ((None) none))))
