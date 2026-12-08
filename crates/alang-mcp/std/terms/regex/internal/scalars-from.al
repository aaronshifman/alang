(namespace regex.internal)
(def scalars-from : (-> String Int Int (! [exn div] (List (Pair Int Int)))) (fn (s n i) (if (>= i n) (Nil) (let ((c (char->int (string-char-at i s)))) (Cons (Pair i c) (scalars-from s n (+ i (width c))))))))
