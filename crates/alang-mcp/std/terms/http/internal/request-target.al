(namespace http.internal)
(def request-target : (-> String
                        String
                        (! [exn]
                          (Result (Pair (Option String) (Pair String String))
                            Unit)))
  (fn (m t)
    (if (is-some (string-find "#" t))
      (Err unit)
      (if (eq t "*")
        (if (eq m "OPTIONS") (Ok (Pair (None) (Pair "*" ""))) (Err unit))
        (if (starts-with "/" t)
          (Ok (Pair (None) (split-target t)))
          (match (url-parse t)
            ((Ok u)
              (parts u
                (fn (sc h port path q)
                  (Ok
                    (Pair (Some (host-port h port (default-port sc)))
                      (Pair path q))))))
            ((Err _) (Err unit))))))))
