(namespace http)
(def with-header : (forall (e)
                     (-> String
                       String
                       (ServerResponse e)
                       (! [exn] (ServerResponse e))))
  (fn (k v resp)
    (if (token? k)
      (if (clean-value? v)
        (match resp
          ((SrvResponse c hs body)
            (SrvResponse c
              (append (without (Cons (lower k) (Nil)) hs)
                (Cons (Pair k v) (Nil)))
              body)))
        (panic
          (string-append "with-header: a control byte in the value of " k)))
      (panic "with-header: the header name is not a token"))))
