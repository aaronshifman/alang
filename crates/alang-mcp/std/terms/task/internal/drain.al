(namespace task.internal)
(def drain
  (fn (c) (match (recv c) ((None) (Nil)) ((Some x) (Cons x (drain c))))))
