(namespace regex.internal)
(def seen? : (-> Int (Tree Int) (! [exn] Bool)) (fn (pc t) (eq (% (shift-right-logical (% pc 62) (get (/ pc 62) t)) 2) 1)))
