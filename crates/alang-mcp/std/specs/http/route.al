(namespace http)
(spec route : (forall (e)
                (-> String
                  String
                  (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                  (! [exn] (Route e))))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons (route-as (route "*" "/p/:x" (tag 299)) "GET" true)
          (Cons (route-as (route "M-SEARCH" "/p/:x" (tag 299)) "M-SEARCH" false)
            (Cons
              (panic-is "bad route pattern `p`: it does not start with /"
                (catch-fault
                  (fn ()
                    (length
                      (match (routes (Cons (route "GET" "p" (tag 1)) (Nil)))
                        ((HttpRouter rs) rs))))))
              (Nil)))))))
  (prop methods
    (fn (m)
      (let ((meth (method-of m)))
        (route-as (route meth "/p/:x" (tag 299)) meth false)))))
