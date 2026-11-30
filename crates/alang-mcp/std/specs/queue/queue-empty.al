(namespace queue)
(spec queue-empty : (forall (a) (Queue a)) (prop empty (fn () (eq (queue-to-list (the (Queue Int) queue-empty)) (Nil)))) (prop size (fn () (eq (queue-size (the (Queue Int) queue-empty)) 0))) (prop valid (fn () (valid (the (Queue Int) queue-empty)))))
