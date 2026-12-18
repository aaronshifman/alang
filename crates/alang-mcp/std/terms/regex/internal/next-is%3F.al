(namespace regex.internal)
(def next-is? : (-> Int (List (Pair Int Int)) (! [] Bool))
  (fn (c cs) (match cs ((Cons (Pair _ d) _) (eq d c)) ((Nil) false))))
