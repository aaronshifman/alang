(namespace http)
(spec url-parse : (-> String (! [exn] (Result Url HttpError)))
  (prop examples (fn () (url-parse-examples url-parse)))
  (prop round-trip
    (fn (sec m n ps q f)
      (let ((u (as-url sec m n ps q)))
        (let ((s (url-show u)))
          (all (fn (x) x)
            (Cons (eq (url-parse s) (Ok u))
              (Cons
                (eq (url-parse (string-append s (string-append "#" f))) (Ok u))
                (Cons
                  (eq
                    (url-parse
                      (string-append "HtTp" (substring 4 (string-length s) s)))
                    (Ok u))
                  (Nil))))))))))
