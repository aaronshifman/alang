(namespace list)
(def partition : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (Pair (List a) (List a))))) (fn (p xs) (match xs ((Nil) (Pair (Nil) (Nil))) ((Cons x r) (let ((keep (p x))) (match (partition p r) ((Pair ys ns) (if keep (Pair (Cons x ys) ns) (Pair ys (Cons x ns))))))))))
