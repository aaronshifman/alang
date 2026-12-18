(namespace queue.internal)
(def parts : (forall (a) (-> (Queue a) (! [] (Pair (List a) (List a)))))
  (fn (q) (match q ((QueueOf _ f _ r) (Pair f r)))))
