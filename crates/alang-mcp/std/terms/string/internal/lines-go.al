(namespace string.internal)
(def lines-go (fn (s fstart i cr xs) (match xs ((Nil) (if (< fstart i) (Cons (substring s fstart (if cr (- i 1) i)) (Nil)) (Nil))) ((Cons c r) (let ((j (+ i (string-length (char->string c))))) (if (eq c #\newline) (Cons (substring s fstart (if cr (- i 1) i)) (lines-go s j j false r)) (lines-go s fstart j (eq c #\return) r)))))))
