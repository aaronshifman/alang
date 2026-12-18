(namespace http.internal)
(def check-request
  (fn (r)
    (match r
      ((HttpRequest m u hs _)
        (parts u
          (fn (_ h p path q)
            (if (token? m)
              (if (eq (addr-parse (addr-show (NetAddr h p)))
                    (Some (NetAddr h p)))
                (if (if (all target-char? (chars path))
                      (all target-char? (chars q))
                      false)
                  (check-headers hs)
                  (Some
                    "the url's path or query holds a control byte, space or DEL"))
                (Some "the url's host or port is not valid"))
              (Some "the method is not a token"))))))))
