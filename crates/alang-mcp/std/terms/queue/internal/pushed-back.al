(namespace queue.internal)
(def pushed-back : (forall (a) (-> (Queue a) a (! [] (Queue a))))
  (fn (q x) (push-back x q)))
