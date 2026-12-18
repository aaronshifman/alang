(namespace queue)
(def push-front : (forall (a) (-> a (Queue a) (! [] (Queue a))))
  (fn (x q) (match q ((QueueOf lf f lr r) (check (+ lf 1) (Cons x f) lr r)))))
