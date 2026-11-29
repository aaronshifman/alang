(namespace string)
(law lines-is-model (fn (xss) (let ((s (join "\n" (map (fn (xs) (join "\r" xs)) xss)))) (if (eq (lines s) (lines-model s)) (if (eq (lines "é\r\nλ\r\r\n\n中\r") (Cons "é" (Cons "λ\r" (Cons "" (Cons "中" (Nil)))))) (eq (lines "\r\n\r") (Cons "" (Cons "" (Nil)))) false) false))))
