(namespace task.internal)
(def start : (forall (a b e) (-> Scope Int (-> a (! e b)) (Chan a) (Chan b) (! [exn async div | e] Unit))) (fn (s n f in out) (fold (fn (v i) (let ((t (spawn s (fn () (work f in out))))) unit)) unit (range 0 (max n 1)))))
