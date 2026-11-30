(namespace queue)
(spec queue-size : (forall (a) (-> (Queue a) (! [] Int))) (prop model (fn (xs ys) (eq (queue-size (fold pushed-back (queue-from-list xs) ys)) (+ (length xs) (length ys))))))
