(namespace task.internal)
(def start : (forall (a b e)
               (-> Scope
                 Int
                 (-> a (! e b))
                 (Chan a)
                 (Chan b)
                 (! [exn async div | e] Unit)))
  (fn (s n f in out)
    (fold (fn (v i) (let ((t (spawn (fn () (work f in out)) s))) unit))
      unit
      (range 0 (max n 1)))))
