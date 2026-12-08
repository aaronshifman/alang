(namespace regex.internal)
(def visit : (-> Int (Tree Int) (! [exn] (Option (Tree Int)))) (fn (pc t) (let ((w (/ pc 62)) (b (% pc 62))) (let ((x (get w t))) (if (eq (% (shift-right-logical b x) 2) 1) (None) (Some (put w (bit-or x (shift-left b 1)) t)))))))
