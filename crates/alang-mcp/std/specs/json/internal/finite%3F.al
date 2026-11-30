(namespace json.internal)
(spec finite? : (-> Json (! [] Bool)) (prop agrees (fn (j) (eq (finite? j) (all is-finite (floats j))))) (prop examples (fn () (if (finite? (JArr (Cons (JFloat 1.0) (Nil)))) (not (finite? (JArr (Cons (JFloat #nan) (Nil))))) false))))
