(namespace task)
(def with-timeout : (forall (a e) (-> Int a (-> Unit (! e a)) (! [exn async | e] a))) (fn (ms fallback thunk) (match (timeout ms thunk) ((Some x) x) ((None) fallback))))
