(namespace http.internal)
(def req-head : (-> Int
                  Bytes
                  (List Bytes)
                  (! [exn]
                    (Result (Pair ServerRequest Frame) (Pair Int String))))
  (fn (mx l hls)
    (match (request-line l)
      ((Err c)
        (Err
          (Pair c
            (if (eq c 505) "http version not supported" "bad request line"))))
      ((Ok (Pair m (Pair t minor)))
        (match (request-target m t)
          ((Err _) (Err (Pair 400 "bad request target")))
          ((Ok (Pair auth (Pair path q)))
            (match (option-map reverse
                     (fold
                       (fn (acc x)
                         (option-bind
                           (fn (hs)
                             (option-map (fn (h) (Cons h hs)) (header x)))
                           acc))
                       (Some (Nil))
                       hls))
              ((None) (Err (Pair 400 "bad header")))
              ((Some hs)
                (let ((hosts (length (fields hs "host"))))
                  (if (if (eq minor 1) (eq hosts 1) (< hosts 2))
                    (if (if (eq minor 0)
                          (is-some (nth 0 (fields hs "transfer-encoding")))
                          false)
                      (Err (Pair 400 "bad framing"))
                      (match (req-framing mx hs)
                        ((Err c)
                          (Err
                            (Pair c
                              (if (eq c 413)
                                "body too large"
                                (if (eq c 501)
                                  "unsupported transfer-encoding"
                                  "bad framing")))))
                        ((Ok fr)
                          (let ((hs2
                                  (match auth
                                    ((None) hs)
                                    ((Some a) (with-authority a hs)))))
                            (Ok
                              (Pair
                                (SrvRequest m
                                  path
                                  q
                                  (query-pairs q)
                                  hs2
                                  #x""
                                  (Pair "" 0)
                                  minor
                                  (Nil))
                                fr))))))
                    (Err (Pair 400 "missing or repeated host"))))))))))))
