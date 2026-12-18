(namespace http.internal)
(spec abort-line : (-> String String String String (! [exn] String))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons
          (eq (abort-line "GET" "/a" "eval.panic" "mid")
            "abort GET /a: eval.panic: mid")
          (Cons
            (eq (abort-line "HEAD" "*" "eval.div_by_zero" "")
              "abort HEAD *: eval.div_by_zero: ")
            (Cons
              (eq (abort-line "GET" "/a\n" "eval.panic" "x\ry")
                "abort GET /a\\x0a: eval.panic: x\\x0dy")
              (Cons
                (eq (abort-line "GET" "/" "eval.panic" "a\tb")
                  "abort GET /: eval.panic: a\tb")
                (Nil))))))))
  (prop like-fault-line
    (fn (m p c msg)
      (let ((a (abort-line m p c msg)) (f (fault-line m p c msg)))
        (eq (string-append "abort" (substring 3 (string-length f) f)) a)))))
