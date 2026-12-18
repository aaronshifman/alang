(namespace fmt)
(spec fmt-template : (-> String
                       (List String)
                       (! [exn] (Result String FmtError)))
  (prop escapes (fn (s) (eq (fmt-template (escape s) (Nil)) (Ok s))))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons
          (eq
            (fmt-template "{} + {} = {}" (Cons "1" (Cons "2" (Cons "3" (Nil)))))
            (Ok "1 + 2 = 3"))
          (Cons (eq (fmt-template "{{{}}}" (Cons "x" (Nil))) (Ok "{x}"))
            (Cons (eq (fmt-template "é{}" (Cons "{}" (Nil))) (Ok "é{}"))
              (Cons (eq (fmt-template "" (Nil)) (Ok ""))
                (Cons
                  (eq (fmt-template "a}b" (Nil))
                    (Err (FmtError 1 "a } must be doubled: }}")))
                  (Cons
                    (eq (fmt-template "é{0}" (Cons "x" (Nil)))
                      (Err (FmtError 2 "a { starts a hole {} or an escape {{")))
                    (Cons
                      (eq (fmt-template "{" (Nil))
                        (Err
                          (FmtError 0 "a { starts a hole {} or an escape {{")))
                      (Nil)))))))))))
  (prop fills
    (fn (ps a)
      (let ((args (map (fn (p) (string-append "<" p)) ps)))
        (eq (fmt-template (join "{}" (map escape (Cons a ps))) args)
          (Ok (fill-model (Cons a ps) args))))))
  (prop too-few
    (fn (s)
      (let ((h (escape s)))
        (eq (fmt-template (string-append h "{}") (Nil))
          (Err (FmtError (string-length h) "more holes than arguments"))))))
  (prop too-many
    (fn (s a)
      (let ((t (escape s)))
        (eq (fmt-template t (Cons a (Nil)))
          (Err (FmtError (string-length t) "more arguments than holes")))))))
