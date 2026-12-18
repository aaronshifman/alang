(namespace http.internal)
(law respond-matches-plain
  (fn (n hs xs fin head w v)
    (let ((c (sample-status n))
          (h (resp-headers (sample-server-response (Nil) #x"" hs 0 false))))
      (if (eq (respond-test head (http-handler (respond-script c h xs fin)))
            (respond-test head (respond-plain c h xs)))
        (let ((two
                (two-requests (string-append "a" (word w))
                  (string-append "b" (word v)))))
          (eq (http-test-raw two (http-handler (respond-script c h xs fin)))
            (http-test-raw two (respond-plain c h xs))))
        false))))
