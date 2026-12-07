(namespace fs.internal)
(def first-seg (fn (s) (match (split "/" s) ((Cons x _) x) ((Nil) s))))
