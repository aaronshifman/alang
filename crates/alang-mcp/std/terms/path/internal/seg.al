(namespace path.internal)
(def seg
  (fn (n)
    (unwrap-or ""
      (nth (% (if (< n 0) (- -1 n) n) 8)
        (Cons "a"
          (Cons "b.c"
            (Cons ".d"
              (Cons "e."
                (Cons "é" (Cons "." (Cons ".." (Cons "" (Nil)))))))))))))
