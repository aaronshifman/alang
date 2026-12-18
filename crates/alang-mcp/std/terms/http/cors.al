(namespace http)
(def cors : (forall (e)
              (-> String
                (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e))))))
  (fn (origin h)
    (fn (req)
      (let ((allow
              (fn (r)
                (let ((a (with-header "Access-Control-Allow-Origin" origin r)))
                  (if (eq origin "*") a (vary-add "Origin" a))))))
        (if (if (eq (req-method req) "OPTIONS")
              (is-some (req-header "Access-Control-Request-Method" req))
              false)
          (let ((base
                  (with-header "Access-Control-Allow-Methods"
                    cors-methods
                    (status 204))))
            (vary-add "Access-Control-Request-Headers"
              (allow
                (with-header "Access-Control-Max-Age"
                  "600"
                  (match (req-header "Access-Control-Request-Headers" req)
                    ((Some hs)
                      (if (clean-value? hs)
                        (with-header "Access-Control-Allow-Headers" hs base)
                        base))
                    ((None) base))))))
          (allow (h req)))))))
