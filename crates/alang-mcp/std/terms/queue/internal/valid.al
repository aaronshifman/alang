(namespace queue.internal)
(def valid : (forall (a) (-> (Queue a) (! [] Bool)))
  (fn (q)
    (match q
      ((QueueOf lf f lr r)
        (if (eq lf (length f))
          (if (eq lr (length r)) (balanced lf lr) false)
          false)))))
