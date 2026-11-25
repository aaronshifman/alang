(namespace list)
(def fold-right (fn (f z xs) (match xs ((Nil) z) ((Cons x r) (f x (fold-right f z r))))))
