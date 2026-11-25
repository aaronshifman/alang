(namespace option)
(spec is-some : (forall (a) (-> (Option a) (! [] Bool))) (prop none (fn () (not (is-some (the (Option Int) (None)))))) (prop not-none (fn (o) (eq (is-some o) (not (is-none o))))) (prop some (fn (x) (is-some (Some x)))))
