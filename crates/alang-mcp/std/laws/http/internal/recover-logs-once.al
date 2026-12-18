(namespace http.internal)
(law recover-logs-once
  (fn (w)
    (let ((p (string-append "/" (word w))) (lines (ref (Nil))))
      (let ((log (fn (l) (ref-set! (Cons l (ref-get lines)) lines))))
        (let ((good (resp-status ((recover-with log echo) (get p)))))
          (let ((bad (resp-status ((recover-with log boom) (get p)))))
            (if (eq good 200)
              (if (eq bad 500)
                (eq (ref-get lines)
                  (Cons
                    (string-append "500 GET "
                      (string-append p ": eval.panic: boom"))
                    (Nil)))
                false)
              false)))))))
