(namespace http.internal)
(def sample-response
  (fn (n reason hs body)
    (let ((c (+ 200 (below n 400))))
      (HttpResponse (if (eq c 204) 200 (if (eq c 304) 200 c))
        (replace "\n" "x" (replace "\r" "x" reason))
        (map
          (fn (p)
            (match p
              ((Pair k v)
                (Pair
                  (string-append "X-"
                    (from-chars
                      (map
                        (fn (ch)
                          (let ((i (char->int ch)))
                            (if (if (> i 32)
                                  (if (< i 127) (not (eq ch #\:)) false)
                                  false)
                              ch
                              #\x)))
                        (chars k))))
                  (string-append "<"
                    (string-append
                      (replace (char->string (int->char 0))
                        "x"
                        (replace "\r" "x" (replace "\n" "x" v)))
                      ">"))))))
          (take 4 hs))
        body))))
