(namespace http)
(spec mount : (forall (e)
                (-> String (Router e) (Router e) (! [exn] (Router e))))
  (prop examples
    (fn ()
      (let ((sub
              (routes
                (Cons (route-get "/" (tag 1))
                  (Cons (route-post "/p/:pid" (tag 2)) (Nil)))))
            (top (routes (Cons (route-get "/x" (tag 3)) (Nil))))
            (bad
              (fn (p s why)
                (panic-is
                  (string-append "bad mount prefix `"
                    (string-append p (string-append "`: " why)))
                  (catch-fault (fn () (select "GET" "/" (mount p s top))))))))
        (let ((r (mount "/u/:id" sub top)))
          (all (fn (x) x)
            (Cons (eq (select "GET" "/x" r) (Chose 0 (Nil)))
              (Cons
                (eq (select "GET" "/u/7" r)
                  (Chose 1 (Cons (Pair "id" "7") (Nil))))
                (Cons
                  (eq (select "POST" "/u/7/p/8" r)
                    (Chose 2
                      (Cons (Pair "id" "7") (Cons (Pair "pid" "8") (Nil)))))
                  (Cons
                    (eq (select "GET" "/u/7/p/8" r) (Wrong (Cons "POST" (Nil))))
                    (Cons (eq (select "GET" "/p/8" r) (NoRoute))
                      (Cons
                        (eq (select "GET" "/x" (mount "/" sub top))
                          (Chose 0 (Nil)))
                        (Cons
                          (eq (select "GET" "/" (mount "/" sub top))
                            (Chose 1 (Nil)))
                          (Cons
                            (eq
                              (select "GET"
                                "/a/b"
                                (mount "/a"
                                  (mount "/b" sub (routes (Nil)))
                                  top))
                              (Chose 1 (Nil)))
                            (Cons
                              (eq
                                (resp-status
                                  ((router-handler (mount "/u/:id" sub top))
                                    (make-request "POST"
                                      "/u/7/p/8"
                                      (Nil)
                                      #x"")))
                                2)
                              (Cons (bad "/a/*r" sub "it has a *rest segment")
                                (Cons (bad "/a/" sub "it ends with /")
                                  (Cons (bad "/u/:id/" sub "it ends with /")
                                    (Cons
                                      (bad "/:pid"
                                        sub
                                        "two parameters are named pid")
                                      (Cons
                                        (panic-is
                                          "bad route pattern `a`: it does not start with /"
                                          (catch-fault
                                            (fn ()
                                              (select "GET"
                                                "/"
                                                (mount "a" sub top)))))
                                        (Cons
                                          (eq
                                            (select "GET"
                                              "/:pid"
                                              (mount "/:pid"
                                                (routes (Nil))
                                                top))
                                            (NoRoute))
                                          (Nil))))))))))))))))))))))
