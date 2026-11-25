; Effect rows are inferred; a pure function prints with no `!`.
;=> twice : (forall (a e) (-> (-> a (! e a)) a (! e a)))
(def twice (fn (f x) (f (f x))))
;=> loud : (-> String (! [io exn] Unit))
(def loud (fn (s) (let ((u (twice (fn (x) (let ((v (println x))) x)) s))) unit)))
;=> count : (forall (a) (-> a (! [st div] a)))
(def count (fn (n) (let ((r (ref n))) (ref-get r))))
