(namespace string)
(def lines (fn (s) (map (fn (l) (if (ends-with l "\r") (substring l 0 (- (string-length l) 1)) l)) (reverse (match (reverse (split s "\n")) ((Cons last r) (if (eq last "") r (Cons last r))) ((Nil) (Nil)))))))
