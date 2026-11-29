(namespace task.internal)
(def feed (fn (c xs) (fold (fn (u x) (send x c)) unit xs)))
