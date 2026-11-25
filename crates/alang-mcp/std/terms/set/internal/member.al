(namespace set.internal)
(def member (fn (x xs) (any (fn (y) (eq (compare y x) 0)) xs)))
