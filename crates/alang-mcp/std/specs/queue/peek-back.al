(namespace queue)
(spec peek-back : (forall (a) (-> (Queue a) (! [] (Option a)))) (prop empty (fn () (eq (peek-back (the (Queue Int) queue-empty)) (None)))) (prop model (fn (xs ys) (eq (peek-back (fold pushed-front (queue-from-list xs) ys)) (last (append (reverse ys) xs))))))
