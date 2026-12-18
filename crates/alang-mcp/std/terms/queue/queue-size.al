(namespace queue)
(def queue-size : (forall (a) (-> (Queue a) (! [] Int)))
  (fn (q) (match q ((QueueOf lf _ lr _) (+ lf lr)))))
