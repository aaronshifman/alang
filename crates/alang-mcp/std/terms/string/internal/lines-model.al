(namespace string.internal)
(def lines-model (fn (s) (let ((without-final-empty (fn (rev) (match rev ((Cons "" before) before) (_ rev))))) (map (fn (l) (if (ends-with l "\r") (substring l 0 (- (string-length l) 1)) l)) (reverse (without-final-empty (reverse (split s "\n"))))))))
