(namespace http)
(spec routes : (forall (e) (-> (List (Route e)) (! [] (Router e))))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons (eq (select "GET" "/" (routes (Nil))) (NoRoute))
          (Cons
            (eq
              (select "GET"
                "/b"
                (routes
                  (Cons (route-get "/a" (tag 1))
                    (Cons (route-get "/b" (tag 2))
                      (Cons (route-get "/b" (tag 3)) (Nil))))))
              (Chose 1 (Nil)))
            (Cons
              (eq
                (select "GET"
                  "/caf%c3%a9"
                  (routes (Cons (route-get "/caf%C3%A9" (tag 1)) (Nil))))
                (Chose 0 (Nil)))
              (Cons
                (eq
                  (select "GET"
                    "/café"
                    (routes (Cons (route-get "/caf%C3%A9" (tag 1)) (Nil))))
                  (Chose 0 (Nil)))
                (Nil)))))))))
