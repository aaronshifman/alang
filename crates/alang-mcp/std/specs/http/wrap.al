(namespace http)
(spec wrap : (forall (e1 e2 e3)
               (->
                 (-> (-> ServerRequest (! [div exn | e2] (ServerResponse e2)))
                   (! []
                     (-> ServerRequest (! [div exn | e3] (ServerResponse e3)))))
                 (-> (-> ServerRequest (! [div exn | e1] (ServerResponse e1)))
                   (! []
                     (-> ServerRequest (! [div exn | e2] (ServerResponse e2)))))
                 (! []
                   (-> (-> ServerRequest (! [div exn | e1] (ServerResponse e1)))
                     (! []
                       (-> ServerRequest
                         (! [div exn | e3] (ServerResponse e3))))))))
  (prop examples
    (fn ()
      (let ((req (internal.get "/p")))
        (all (fn (x) x)
          (Cons
            (eq (seen ((wrap (add "a") (add "b")) echo) req)
              (Pair 200
                (Pair
                  (Cons (Pair "Content-Type" "text/plain; charset=utf-8")
                    (Cons (Pair "x-b" "1") (Cons (Pair "x-a" "1") (Nil))))
                  (string->bytes "/p"))))
            (Cons
              (eq
                (resp-status
                  ((wrap (limit-body 0) (cors "*")) echo
                    (make-request "POST" "/" (Nil) #x"61")))
                413)
              (Cons
                (eq
                  (resp-headers
                    ((wrap (cors "*") (limit-body 0)) echo
                      (make-request "POST" "/" (Nil) #x"61")))
                  (Cons (Pair "Content-Type" "text/plain; charset=utf-8")
                    (Cons (Pair "Access-Control-Allow-Origin" "*") (Nil))))
                (Nil)))))))))
