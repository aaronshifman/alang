(namespace regex.internal)
(def size-all : (-> Int (List Ast) (! [] Int))
  (fn (k xs)
    (match xs ((Nil) 0) ((Cons x r) (+ (+ k (size x)) (size-all k r))))))
