(namespace http.internal)
(law urls-agree
  (fn (sec m n ps q f bsec bm bn bps bq r)
    (let ((u (as-url sec m n ps q)))
      (let ((s (url-show u)))
        (all (fn (x) x)
          (Cons (eq (url-parse s) (Ok u))
            (Cons
              (eq (url-parse (string-append s (string-append "#" f))) (Ok u))
              (Cons (resolves url-resolve sec m n ps q bsec bm bn bps bq r)
                (Nil)))))))))
