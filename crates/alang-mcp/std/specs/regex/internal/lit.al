(namespace regex.internal)
(spec lit : (-> Bool Int (! [] Ast)) (prop examples (fn () (all (fn (b) b) (Cons (eq (lit false 97) (AClass false (Cons (Pair 97 97) (Nil)))) (Cons (eq (lit true 97) (AClass false (Cons (Pair 65 65) (Cons (Pair 97 97) (Nil))))) (Cons (eq (lit true 49) (AClass false (Cons (Pair 49 49) (Nil)))) (Nil))))))))
