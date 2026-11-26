(namespace map)
(law map-update-keeps-stored-key (fn (x) (let ((a (array-new 1 x)) (b (array-new 1 x))) (let ((m (map-update (fn (o) (Some 2)) (map-put map-empty a 1) b))) (let ((u (array-set! b 0 (+ x 1)))) (match (map-to-list m) ((Cons (Pair k v) r) (if (eq v 2) (if (eq r (Nil)) (eq (array-get k 0) x) false) false)) ((Nil) false)))))))
