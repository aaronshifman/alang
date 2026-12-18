(namespace string.internal)
(def drop-spaces : (-> (List Char) (! [] (List Char)))
  (fn (cs)
    (match cs ((Nil) cs) ((Cons c r) (if (is-space c) (drop-spaces r) cs)))))
