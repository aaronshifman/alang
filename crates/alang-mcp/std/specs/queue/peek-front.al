(namespace queue)
(spec peek-front : (forall (a) (-> (Queue a) (! [] (Option a)))) (prop empty (fn () (eq (peek-front (the (Queue Int) queue-empty)) (None)))) (prop model (fn (xs ys) (eq (peek-front (fold pushed-back (queue-from-list xs) ys)) (match (append xs ys) ((Nil) (None)) ((Cons x _) (Some x)))))))
