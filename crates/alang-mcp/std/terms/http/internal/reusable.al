(namespace http.internal)
(def reusable
  (fn (old r rest)
    (match r
      ((HttpResponse code _ hs _)
        (if (> (bytes-length rest) 0)
          false
          (if (eq code 101)
            false
            (if (connection-has hs "close")
              false
              (if (if old (not (connection-has hs "keep-alive")) false)
                false
                (not
                  (if (is-some (header-get "transfer-encoding" hs))
                    (is-some (header-get "content-length" hs))
                    false))))))))))
