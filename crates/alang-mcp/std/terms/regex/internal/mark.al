(namespace regex.internal)
(def mark : (-> Int (Tree Int) (! [exn] (Tree Int))) (fn (pc t) (let ((w (/ pc 62))) (put w (bit-or (get w t) (shift-left (% pc 62) 1)) t))))
