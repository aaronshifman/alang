(namespace http)
(spec timeout-each : (forall (e)
                       (-> Int
                         (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                         (! []
                           (-> ServerRequest
                             (! [div exn async | e]
                               (ServerResponse [async | e]))))))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons
          (panicked?
            (catch-fault
              (fn ()
                (resp-status ((timeout-each 1000 boom) (internal.get "/"))))))
          (Cons
            (eq
              (resp-headers
                ((timeout-each 1000
                   (fn (req) (with-header "X" "1" (status 201))))
                  (internal.get "/")))
              (Cons (Pair "X" "1") (Nil)))
            (Nil))))))
  (prop passes
    (fn (w)
      (let ((p (string-append "/" (word w))))
        (eq (seen (timeout-each 1000 echo) (internal.get p))
          (seen echo (internal.get p)))))))
