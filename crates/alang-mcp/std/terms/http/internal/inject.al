(namespace http.internal)
(def inject (fn (s c n) (let ((cs (chars s))) (let ((i (below n (+ 1 (length cs))))) (from-chars (append (take cs i) (Cons c (drop cs i))))))))
