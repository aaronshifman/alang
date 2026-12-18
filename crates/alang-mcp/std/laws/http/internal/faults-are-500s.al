(namespace http.internal)
(law faults-are-500s
  (fn (w)
    (let ((p (string-append "/" (word w)))
          (e500 (expect-text 500 "Internal Server Error" false)))
      (if (eq
            (run-conn (gots (Cons (get-text p) (Cons (get-text p) (Nil)))) boom)
            (Pair (bytes-append e500 e500)
              (Cons
                (string-append "500 GET "
                  (string-append p ": eval.panic: boom"))
                (Cons
                  (string-append "500 GET "
                    (string-append p ": eval.panic: boom"))
                  (Nil)))))
        (eq
          (run-conn (gots (Cons (get-text p) (Nil)))
            (fn (req)
              (SrvResponse 200 (Cons (Pair "X" "a\nb") (Nil)) (BodyFull #x""))))
          (Pair e500
            (Cons
              (string-append "500 GET "
                (string-append p ": http.bad_response: header X"))
              (Nil))))
        false))))
