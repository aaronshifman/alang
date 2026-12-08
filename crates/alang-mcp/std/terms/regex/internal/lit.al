(namespace regex.internal)
(def lit : (-> Bool Int (! [] Ast)) (fn (ci c) (let ((rs (Cons (Pair c c) (Nil)))) (AClass false (if ci (fold-case rs) rs)))))
