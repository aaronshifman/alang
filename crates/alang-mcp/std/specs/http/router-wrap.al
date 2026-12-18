(namespace http)
(spec router-wrap : (forall (e)
                      (->
                        (->
                          (-> ServerRequest
                            (! [div exn | e] (ServerResponse e)))
                          (! []
                            (-> ServerRequest
                              (! [div exn | e] (ServerResponse e)))))
                        (Router e)
                        (! [] (Router e))))
  (prop examples
    (fn ()
      (let ((r
              (router-wrap (add-x "1")
                (routes
                  (Cons (route-get "/a" (tag 201))
                    (Cons (route-get "/b" (tag 202)) (Nil))))))
            (call
              (fn (r m p) ((router-handler r) (make-request m p (Nil) #x"")))))
        (all (fn (x) x)
          (Cons
            (eq (resp-headers (call r "GET" "/a"))
              (Cons (Pair "X-W" "1") (Nil)))
            (Cons (eq (resp-status (call r "GET" "/b")) 202)
              (Cons
                (eq (resp-headers (call r "GET" "/b"))
                  (Cons (Pair "X-W" "1") (Nil)))
                (Cons
                  (eq
                    (resp-headers (call (router-wrap (add-x "2") r) "GET" "/a"))
                    (Cons (Pair "X-W" "2") (Nil)))
                  (Cons (eq (resp-status (call r "GET" "/c")) 404)
                    (Cons
                      (eq (header-get "X-W" (resp-headers (call r "GET" "/c")))
                        (None))
                      (Cons (eq (select "GET" "/b" r) (Chose 1 (Nil)))
                        (Nil)))))))))))))
