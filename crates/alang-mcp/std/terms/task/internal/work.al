(namespace task.internal)
(def work : (forall (a b e) (-> (-> a (! e b)) (Chan a) (Chan b) (! [exn async div | e] Unit))) (fn (f in out) (match (recv in) ((None) unit) ((Some x) (let ((u (send (f x) out))) (work f in out))))))
