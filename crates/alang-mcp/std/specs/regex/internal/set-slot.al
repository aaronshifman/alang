(namespace regex.internal)
(spec set-slot : (-> Int Int (List Int) (! [] (List Int))) (prop examples (fn () (let ((cs (Cons 1 (Cons 2 (Cons 3 (Nil)))))) (list.all (fn (x) x) (Cons (eq (set-slot 0 9 cs) (Cons 9 (Cons 2 (Cons 3 (Nil))))) (Cons (eq (set-slot 2 9 cs) (Cons 1 (Cons 2 (Cons 9 (Nil))))) (Cons (eq (set-slot 3 9 cs) cs) (Cons (eq (set-slot 0 9 (Nil)) (Nil)) (Nil))))))))))
