(namespace set.internal)
(def agrees (fn (s xs) (if (valid s) (eq (set-to-list s) xs) false)))
