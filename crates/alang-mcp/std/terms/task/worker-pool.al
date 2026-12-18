(namespace task)
(def worker-pool : (forall (a b e)
                     (-> Int
                       (-> a (! e b))
                       (Chan a)
                       (Chan b)
                       (! [exn async div | e] Unit)))
  (fn (n f in out)
    (let ((u (scope (fn (s) (start s n f in out))))) (close out))))
