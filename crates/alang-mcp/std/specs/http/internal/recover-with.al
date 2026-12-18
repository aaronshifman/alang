(namespace http.internal)
(spec recover-with : (forall (e)
                       (-> (-> String (! [div exn | e] Unit))
                         (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                         (! []
                           (-> ServerRequest
                             (! [div exn | e] (ServerResponse e))))))
  (prop examples
    (fn ()
      (let ((quiet (fn (l) unit)) (shout (fn (l) (panic l))))
        (all (fn (x) x)
          (Cons
            (eq
              (catch-fault
                (fn () (resp-status ((recover-with shout boom) (get "/")))))
              (Err (Pair "eval.panic" "500 GET /: eval.panic: boom")))
            (Cons
              (eq
                (catch-fault
                  (fn ()
                    (resp-status
                      ((recover-with shout
                         (fn (req) (text 200 (from-int (/ 1 0)))))
                        (get "/a")))))
                (Err
                  (Pair "eval.panic"
                    "500 GET /a: eval.div_by_zero: division by zero")))
              (Cons
                (resp-is
                  ((recover-with quiet (fn (req) (status 204))) (get "/"))
                  204
                  (Nil)
                  #x"")
                (Nil))))))))
  (prop faults
    (fn (w)
      (let ((p (string-append "/" (word w))) (quiet (fn (l) unit)))
        (if (resp-is ((recover-with quiet boom) (get p))
              500
              (text-type "text/plain")
              (string->bytes "Internal Server Error"))
          (eq
            (catch-fault
              (fn ()
                (resp-status
                  ((recover-with (fn (l) (panic l)) boom)
                    (make-request "PUT" p (Nil) #x"")))))
            (Err
              (Pair "eval.panic"
                (string-append "500 PUT "
                  (string-append p ": eval.panic: boom")))))
          false))))
  (prop passes
    (fn (w)
      (let ((p (string-append "/" (word w))))
        (eq
          (catch-fault
            (fn () (seen (recover-with (fn (l) (panic l)) echo) (get p))))
          (Ok (Pair 200 (Pair (text-type "text/plain") (string->bytes p)))))))))
