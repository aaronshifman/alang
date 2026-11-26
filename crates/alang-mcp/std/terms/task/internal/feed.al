(namespace task.internal)
(def feed (fn (c xs) (fold (fn (u x) (send c x)) unit xs)))
