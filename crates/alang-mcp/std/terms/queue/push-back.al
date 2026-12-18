(namespace queue)
(def push-back : (forall (a) (-> a (Queue a) (! [] (Queue a))))
  (fn (x q) (match q ((QueueOf lf f lr r) (check lf f (+ lr 1) (Cons x r))))))
