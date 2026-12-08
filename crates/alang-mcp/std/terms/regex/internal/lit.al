(namespace regex.internal)
(def lit : (-> Bool Int (! [] Ast)) (fn (ci c) (let ((o (other-case c))) (AClass false (if (if ci (< o c) false) (Cons (Pair o o) (Cons (Pair c c) (Nil))) (if (if ci (> o c) false) (Cons (Pair c c) (Cons (Pair o o) (Nil))) (Cons (Pair c c) (Nil))))))))
