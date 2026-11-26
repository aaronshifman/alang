(namespace task.internal)
(def race-all : (forall (a e) (-> (List (-> Unit (! e a))) (! [exn async div | e] (Option a)))) (fn (ts) (match ts ((Nil) (None)) ((Cons t (Nil)) (Some (t))) ((Cons t r) (match (race (the (-> Unit (! [exn async div | e] a)) (fn () (t))) (fn () (race-all r))) ((Left x) (Some x)) ((Right y) y))))))
