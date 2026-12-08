(namespace regex.internal)
(def ic : (-> Int (! [] Inst)) (fn (c) (IClass false (Cons (Pair c c) (Nil)))))
