(namespace string.internal)
(def lines-go (fn (s fstart i cr xs) (match xs ((Nil) (if (< fstart i) (Cons (substring fstart (if cr (- i 1) i) s) (Nil)) (Nil))) ((Cons c r) (let ((j (+ i (string-length (char->string c))))) (if (eq c #\newline) (Cons (substring fstart (if cr (- i 1) i) s) (lines-go s j j false r)) (lines-go s fstart j (eq c #\return) r)))))))
