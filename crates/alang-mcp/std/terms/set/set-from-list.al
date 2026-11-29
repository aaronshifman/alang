(namespace set)
(def set-from-list (fn (xs) (fold (fn (acc x) (set-add x acc)) set-empty xs)))
