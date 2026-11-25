(namespace path.internal)
(def seg (fn (n) (unwrap-or (nth (Cons "a" (Cons "b.c" (Cons ".d" (Cons "e." (Cons "é" (Cons "." (Cons ".." (Cons "" (Nil))))))))) (% (if (< n 0) (- -1 n) n) 8)) "")))
