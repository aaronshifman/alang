(namespace set)
(def set-from-list (fn (xs) (fold set-add set-empty xs)))
