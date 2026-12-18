(namespace fmt.internal)
(spec scan : (-> String
               Bytes
               Int
               Int
               Int
               (List String)
               (List String)
               (! [exn div] (Result String FmtError)))
  (prop braces
    (fn (s u a)
      (let ((t
              (string-append (escape (string-append s "{"))
                (string-append "{}" (escape (string-append "}" u))))))
        (eq
          (scan t (string->bytes t) (string-length t) 0 0 (Cons a (Nil)) (Nil))
          (Ok
            (string-append s
              (string-append "{" (string-append a (string-append "}" u)))))))))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons
          (eq (scan "a{}b" (string->bytes "a{}b") 4 0 0 (Cons "1" (Nil)) (Nil))
            (Ok "a1b"))
          (Cons
            (eq (scan "{{}}" (string->bytes "{{}}") 4 0 0 (Nil) (Nil))
              (Ok "{}"))
            (Cons
              (eq (scan "a}b" (string->bytes "a}b") 3 0 0 (Nil) (Nil))
                (Err (FmtError 1 "a } must be doubled: }}")))
              (Cons
                (eq (scan "}" (string->bytes "}") 1 0 0 (Nil) (Nil))
                  (Err (FmtError 0 "a } must be doubled: }}")))
                (Cons
                  (eq (scan "x{0}" (string->bytes "x{0}") 4 0 0 (Nil) (Nil))
                    (Err (FmtError 1 "a { starts a hole {} or an escape {{")))
                  (Cons
                    (eq (scan "{" (string->bytes "{") 1 0 0 (Nil) (Nil))
                      (Err (FmtError 0 "a { starts a hole {} or an escape {{")))
                    (Nil))))))))))
  (prop fills
    (fn (ps a)
      (let ((args (map (fn (p) (string-append "<" p)) ps))
            (t (join "{}" (map escape (Cons a ps)))))
        (eq (scan t (string->bytes t) (string-length t) 0 0 args (Nil))
          (Ok (fill-model (Cons a ps) args))))))
  (prop lone-close
    (fn (s u)
      (let ((h (escape s)))
        (let ((t (string-append h (string-append "}x" (escape u)))))
          (eq (scan t (string->bytes t) (string-length t) 0 0 (Nil) (Nil))
            (Err (FmtError (string-length h) "a } must be doubled: }}")))))))
  (prop lone-open
    (fn (s u)
      (let ((h (escape s)))
        (let ((t (string-append h (string-append "{x" (escape u)))))
          (eq (scan t (string->bytes t) (string-length t) 0 0 (Nil) (Nil))
            (Err
              (FmtError (string-length h)
                "a { starts a hole {} or an escape {{")))))))
  (prop resumes
    (fn (s u)
      (let ((t (string-append s (escape u))) (k (string-length s)))
        (eq
          (scan t
            (string->bytes t)
            (string-length t)
            k
            k
            (Nil)
            (Cons "x" (Nil)))
          (Ok (string-append "x" u))))))
  (prop too-few
    (fn (ps a)
      (let ((args (map (fn (p) (string-append "<" p)) ps))
            (h (join "{}" (map escape (Cons a ps)))))
        (let ((t (string-append h "{}")))
          (eq (scan t (string->bytes t) (string-length t) 0 0 args (Nil))
            (Err (FmtError (string-length h) "more holes than arguments")))))))
  (prop too-many
    (fn (s a)
      (let ((t (escape s)))
        (eq
          (scan t (string->bytes t) (string-length t) 0 0 (Cons a (Nil)) (Nil))
          (Err (FmtError (string-length t) "more arguments than holes")))))))
