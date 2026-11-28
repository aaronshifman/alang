(namespace http.internal)
(law urls-agree (fn (m n ps q f bm bn bps bq r) (let ((u (as-url m n ps q))) (let ((s (url-show u))) (all (fn (x) x) (Cons (eq (url-parse s) (Ok u)) (Cons (eq (url-parse (string-append s (string-append "#" f))) (Ok u)) (Cons (resolves url-resolve m n ps q bm bn bps bq r) (Nil)))))))))
