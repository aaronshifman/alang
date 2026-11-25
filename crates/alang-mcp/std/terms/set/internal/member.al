(namespace set.internal)
(def member (fn (x xs) (any (fn (y) (eq y x)) xs)))
