(namespace http.internal)
(spec escape-controls : (-> String (! [exn] String))
  (prop clean (fn (s) (let ((t (as-value s))) (eq (escape-controls t) t))))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons (eq (escape-controls "a\nb") "a\\x0ab")
          (Cons (eq (escape-controls "\r") "\\x0d")
            (Cons (eq (escape-controls "a\tb é") "a\tb é")
              (Cons
                (eq
                  (escape-controls
                    (from-chars
                      (Cons (int->char 0)
                        (Cons (int->char 31)
                          (Cons (int->char 127) (Cons (int->char 32) (Nil)))))))
                  "\\x00\\x1f\\x7f ")
                (Cons
                  (eq
                    (escape-controls
                      (from-chars
                        (Cons (int->char 16)
                          (Cons (int->char 25) (Cons (int->char 27) (Nil))))))
                    "\\x10\\x19\\x1b")
                  (Nil))))))))))
