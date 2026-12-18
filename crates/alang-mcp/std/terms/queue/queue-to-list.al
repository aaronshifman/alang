(namespace queue)
(def queue-to-list : (forall (a) (-> (Queue a) (! [] (List a))))
  (fn (q) (match q ((QueueOf _ f _ r) (append f (rev-onto r (Nil)))))))
