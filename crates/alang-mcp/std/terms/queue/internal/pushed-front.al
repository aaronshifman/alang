(namespace queue.internal)
(def pushed-front : (forall (a) (-> (Queue a) a (! [] (Queue a))))
  (fn (q x) (push-front x q)))
