(namespace http.internal)
(def safe-rel : (-> String (! [exn] (Option String))) (fn (rel) (if (any (fn (c) (any (fn (k) (eq (char->int c) k)) (Cons 92 (Cons 0 (Nil))))) (chars rel)) (None) (if (any (fn (s) (if (eq s "") true (starts-with "." s))) (split "/" rel)) (None) (Some rel)))))
