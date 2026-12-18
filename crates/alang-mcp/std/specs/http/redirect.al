(namespace http)
(spec redirect : (forall (e) (-> Int String (! [exn] (ServerResponse e))))
  (requires redirect-status (fn (code location) (redirect-status? code)))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons
          (resp-is (redirect 303 "/a?b=c d")
            303
            (Cons (Pair "Location" "/a?b=c d") (Nil))
            #x"")
          (Cons
            (resp-is (redirect 307 "a\tb")
              307
              (Cons (Pair "Location" "a\tb") (Nil))
              #x"")
            (Cons
              (eq
                (catch-fault (fn () (resp-status (redirect 308 "https://x/"))))
                (Ok 308))
              (Cons
                (eq (catch-fault (fn () (resp-status (redirect 200 "/"))))
                  (Err
                    (Pair "eval.panic" "redirect: not a redirect status: 200")))
                (Cons
                  (panicked?
                    (catch-fault (fn () (resp-status (redirect 300 "/")))))
                  (Cons
                    (panicked?
                      (catch-fault (fn () (resp-status (redirect 304 "/")))))
                    (Cons
                      (panicked?
                        (catch-fault (fn () (resp-status (redirect 309 "/")))))
                      (Cons
                        (eq
                          (catch-fault
                            (fn ()
                              (resp-status
                                (redirect 302 "/a\r\nSet-Cookie: x"))))
                          (Err
                            (Pair "eval.panic"
                              "redirect: the location holds a control byte")))
                        (Cons
                          (panicked?
                            (catch-fault
                              (fn ()
                                (resp-status
                                  (redirect 302
                                    (char->string (int->char 0)))))))
                          (Nil)))))))))))))
  (prop located
    (fn (l)
      (let ((loc (as-value l)))
        (all
          (fn (c)
            (resp-is (redirect c loc)
              c
              (Cons (Pair "Location" loc) (Nil))
              #x""))
          redirects))))
  (prop other-codes
    (fn (n)
      (let ((c (below n 1000)))
        (if (any (fn (x) (eq x c)) redirects)
          true
          (panicked? (catch-fault (fn () (resp-status (redirect c "/"))))))))))
