(namespace http.internal)
(def url-parse-examples
  (fn (parse)
    (all (fn (x) x)
      (Cons
        (all (fn (s) (eq (parse s) (Err (BadUrl))))
          (Cons ""
            (Cons "http"
              (Cons "http:/h"
                (Cons "http//h"
                  (Cons "http://"
                    (Cons "http:///a"
                      (Cons "http://h::/"
                        (Cons "http://h:x/"
                          (Cons "http://h:65536/"
                            (Cons "http://u@h/"
                              (Cons "http://a b/"
                                (Cons "http://h/a b"
                                  (Cons "http://h/a\tb"
                                    (Cons "http://h?a b"
                                      (Cons
                                        (string-append "http://h/a"
                                          (char->string (int->char 127)))
                                        (Cons "http://[::1/"
                                          (Cons "http://::1/"
                                            (Cons "http://h:80:80/"
                                              (Cons "://h"
                                                (Cons "http://#x"
                                                  (Cons "1h://x"
                                                    (Cons "h_x://y"
                                                      (Cons "http://h/\r\nX: 1"
                                                        (Cons "https"
                                                          (Cons "https:/h"
                                                            (Cons "hTTps://"
                                                              (Cons
                                                                "https://u@h/"
                                                                (Cons
                                                                  "https://h:65536/"
                                                                  (Cons
                                                                    "https://h/a b"
                                                                    (Cons
                                                                      "https:h"
                                                                      (Cons
                                                                        "mailto:a"
                                                                        (Cons
                                                                          "a+b-c.d:x"
                                                                          (Cons
                                                                            "localhost:8080"
                                                                            (Cons
                                                                              "ftp:/h/"
                                                                              (Cons
                                                                                "h:x//y"
                                                                                (Nil)))))))))))))))))))))))))))))))))))))
        (Cons
          (all (fn (s) (eq (parse s) (Err (UnsupportedScheme))))
            (Cons "ftp://h"
              (Cons "FTP://x/y"
                (Cons "h://x"
                  (Cons "httpx://h"
                    (Cons "xhttp://h"
                      (Cons "httpss://h" (Cons "a+b-c.d://x" (Nil)))))))))
          (Cons
            (all (fn (p) (match p ((Pair s u) (eq (parse s) (Ok u)))))
              (Cons (Pair "http://h" (HttpUrl "h" 80 "/" ""))
                (Cons (Pair "HTTP://H:8080" (HttpUrl "H" 8080 "/" ""))
                  (Cons (Pair "http://h?q" (HttpUrl "h" 80 "/" "q"))
                    (Cons (Pair "http://h/a?b?c" (HttpUrl "h" 80 "/a" "b?c"))
                      (Cons (Pair "http://h/#f" (HttpUrl "h" 80 "/" ""))
                        (Cons (Pair "http://h/a#f?x" (HttpUrl "h" 80 "/a" ""))
                          (Cons
                            (Pair "http://[::1]:8080/a?b"
                              (HttpUrl "::1" 8080 "/a" "b"))
                            (Cons
                              (Pair "http://1.2.3.4:0/"
                                (HttpUrl "1.2.3.4" 0 "/" ""))
                              (Cons
                                (Pair "http://h:080/" (HttpUrl "h" 80 "/" ""))
                                (Cons
                                  (Pair "http://h/a/../b"
                                    (HttpUrl "h" 80 "/a/../b" ""))
                                  (Cons
                                    (Pair "http://h/é" (HttpUrl "h" 80 "/é" ""))
                                    (Cons
                                      (Pair "http://[::1]"
                                        (HttpUrl "::1" 80 "/" ""))
                                      (Cons
                                        (Pair "http://h:65535?"
                                          (HttpUrl "h" 65535 "/" ""))
                                        (Cons
                                          (Pair "http://h:/x"
                                            (HttpUrl "h" 80 "/x" ""))
                                          (Cons
                                            (Pair "http://[::1]:"
                                              (HttpUrl "::1" 80 "/" ""))
                                            (Cons
                                              (Pair "http://h//a"
                                                (HttpUrl "h" 80 "//a" ""))
                                              (Cons
                                                (Pair "http://h?/a"
                                                  (HttpUrl "h" 80 "/" "/a"))
                                                (Cons
                                                  (Pair "http://h:443/"
                                                    (HttpUrl "h" 443 "/" ""))
                                                  (Cons
                                                    (Pair "https://h"
                                                      (HttpsUrl "h" 443 "/" ""))
                                                    (Cons
                                                      (Pair "HTTPS://H:8443/a?b"
                                                        (HttpsUrl "H"
                                                          8443
                                                          "/a"
                                                          "b"))
                                                      (Cons
                                                        (Pair "hTTpS://h/x#f"
                                                          (HttpsUrl "h"
                                                            443
                                                            "/x"
                                                            ""))
                                                        (Cons
                                                          (Pair "https://h:443/"
                                                            (HttpsUrl "h"
                                                              443
                                                              "/"
                                                              ""))
                                                          (Cons
                                                            (Pair "https://h:80"
                                                              (HttpsUrl "h"
                                                                80
                                                                "/"
                                                                ""))
                                                            (Cons
                                                              (Pair
                                                                "https://[::1]:/x"
                                                                (HttpsUrl "::1"
                                                                  443
                                                                  "/x"
                                                                  ""))
                                                              (Cons
                                                                (Pair
                                                                  "https://h:/"
                                                                  (HttpsUrl "h"
                                                                    443
                                                                    "/"
                                                                    ""))
                                                                (Cons
                                                                  (Pair
                                                                    "https://h?q"
                                                                    (HttpsUrl
                                                                      "h"
                                                                      443
                                                                      "/"
                                                                      "q"))
                                                                  (Nil))))))))))))))))))))))))))))
            (Nil)))))))
