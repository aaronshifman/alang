(namespace option)
(spec is-none : (forall (a) (-> (Option a) (! [] Bool))) (prop none (fn () (is-none (the (Option Int) (None))))) (prop not-some (fn (o) (eq (is-none o) (not (is-some o))))) (prop some (fn (x) (not (is-none (Some x))))))
