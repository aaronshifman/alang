(namespace queue.internal)
(def built : (forall (a) (-> (List a) (List a) (List a) (! [] (Queue a))))
  (fn (xs back front)
    (fold pushed-front (fold pushed-back (queue-from-list xs) back) front)))
