(namespace http.internal)
(def redirect-examples
  (fn (redirect)
    (let ((u (HttpUrl "h" 80 "/a/b" "q"))
          (su (HttpsUrl "h" 443 "/a/b" "q"))
          (hs
            (Cons (Pair "Host" "h")
              (Cons (Pair "Content-Type" "text/plain")
                (Cons (Pair "X" "1")
                  (Cons (Pair "content-length" "2")
                    (Cons (Pair "Transfer-Encoding" "chunked") (Nil)))))))
          (auth
            (Cons (Pair "Authorization" "Basic x")
              (Cons (Pair "X" "1")
                (Cons (Pair "PROXY-Authorization" "p")
                  (Cons (Pair "cookie" "c=1") (Nil))))))
          (loc
            (fn (l)
              (Cons (Pair "Server" "s") (Cons (Pair "location" l) (Nil))))))
      (let ((post (HttpRequest "POST" u hs #x"6869"))
            (got (fn (code req l) (redirect code req (loc l))))
            (kept
              (fn (m path)
                (Some
                  (Ok
                    (HttpRequest m
                      (HttpUrl "h" 80 path "")
                      (without (Cons "host" (Nil)) hs)
                      #x"6869")))))
            (as-get
              (fn (m path)
                (Some
                  (Ok
                    (HttpRequest m
                      (HttpUrl "h" 80 path "")
                      (Cons (Pair "X" "1") (Nil))
                      #x""))))))
        (all (fn (x) x)
          (Cons (eq (got 301 post "/x") (as-get "GET" "/x"))
            (Cons (eq (got 302 post "/x") (as-get "GET" "/x"))
              (Cons (eq (got 303 post "/x") (as-get "GET" "/x"))
                (Cons
                  (eq (got 303 (HttpRequest "HEAD" u hs #x"") "/x")
                    (Some
                      (Ok
                        (HttpRequest "HEAD"
                          (HttpUrl "h" 80 "/x" "")
                          (without (Cons "host" (Nil)) hs)
                          #x""))))
                  (Cons
                    (eq (got 303 (HttpRequest "PUT" u hs #x"6869") "c")
                      (as-get "GET" "/a/c"))
                    (Cons
                      (eq (got 303 (HttpRequest "DELETE" u hs #x"6869") "/x")
                        (as-get "GET" "/x"))
                      (Cons
                        (eq (got 303 (HttpRequest "GET" u hs #x"6869") "/x")
                          (as-get "GET" "/x"))
                        (Cons
                          (eq (got 301 (HttpRequest "PUT" u hs #x"6869") "/x")
                            (kept "PUT" "/x"))
                          (Cons
                            (eq (got 302 (HttpRequest "PUT" u hs #x"6869") "/x")
                              (kept "PUT" "/x"))
                            (Cons
                              (eq
                                (got 301
                                  (HttpRequest "DELETE" u hs #x"6869")
                                  "/x")
                                (kept "DELETE" "/x"))
                              (Cons
                                (eq
                                  (got 302
                                    (HttpRequest "post" u hs #x"6869")
                                    "/x")
                                  (kept "post" "/x"))
                                (Cons
                                  (eq
                                    (got 301
                                      (HttpRequest "HEAD" u hs #x"6869")
                                      "/x")
                                    (kept "HEAD" "/x"))
                                  (Cons
                                    (eq (got 307 post "/x") (kept "POST" "/x"))
                                    (Cons
                                      (eq (got 308 post "http://o:81/y?z")
                                        (Some
                                          (Ok
                                            (HttpRequest "POST"
                                              (HttpUrl "o" 81 "/y" "z")
                                              (without (Cons "host" (Nil)) hs)
                                              #x"6869"))))
                                      (Cons
                                        (eq
                                          (got 308
                                            (HttpRequest "PUT" u (Nil) #x"")
                                            "../c")
                                          (Some
                                            (Ok
                                              (HttpRequest "PUT"
                                                (HttpUrl "h" 80 "/c" "")
                                                (Nil)
                                                #x""))))
                                        (Cons
                                          (eq
                                            (got 301
                                              (HttpRequest "GET" u (Nil) #x"")
                                              "")
                                            (Some
                                              (Ok
                                                (HttpRequest "GET"
                                                  u
                                                  (Nil)
                                                  #x""))))
                                          (Cons
                                            (eq
                                              (got 307
                                                (HttpRequest "GET" u auth #x"")
                                                "/x")
                                              (Some
                                                (Ok
                                                  (HttpRequest "GET"
                                                    (HttpUrl "h" 80 "/x" "")
                                                    auth
                                                    #x""))))
                                            (Cons
                                              (eq
                                                (got 303
                                                  (HttpRequest "POST"
                                                    u
                                                    auth
                                                    #x"")
                                                  "http://h:80/x")
                                                (Some
                                                  (Ok
                                                    (HttpRequest "GET"
                                                      (HttpUrl "h" 80 "/x" "")
                                                      auth
                                                      #x""))))
                                              (Cons
                                                (eq
                                                  (got 307
                                                    (HttpRequest "GET"
                                                      u
                                                      auth
                                                      #x"")
                                                    "http://h:81/x")
                                                  (Some
                                                    (Ok
                                                      (HttpRequest "GET"
                                                        (HttpUrl "h" 81 "/x" "")
                                                        (Cons (Pair "X" "1")
                                                          (Nil))
                                                        #x""))))
                                                (Cons
                                                  (eq
                                                    (got 302
                                                      (HttpRequest "GET"
                                                        u
                                                        auth
                                                        #x"")
                                                      "//o/x")
                                                    (Some
                                                      (Ok
                                                        (HttpRequest "GET"
                                                          (HttpUrl "o"
                                                            80
                                                            "/x"
                                                            "")
                                                          (Cons (Pair "X" "1")
                                                            (Nil))
                                                          #x""))))
                                                  (Cons
                                                    (eq
                                                      (got 303
                                                        (HttpRequest "POST"
                                                          u
                                                          (append auth hs)
                                                          #x"6869")
                                                        "http://o/x")
                                                      (Some
                                                        (Ok
                                                          (HttpRequest "GET"
                                                            (HttpUrl "o"
                                                              80
                                                              "/x"
                                                              "")
                                                            (Cons (Pair "X" "1")
                                                              (Cons
                                                                (Pair "X" "1")
                                                                (Nil)))
                                                            #x""))))
                                                    (Cons
                                                      (eq
                                                        (got 302
                                                          post
                                                          "ftp://h/")
                                                        (Some
                                                          (Err
                                                            (UnsupportedScheme))))
                                                      (Cons
                                                        (eq
                                                          (got 307
                                                            post
                                                            "ftp:/h/")
                                                          (Some (Err (BadUrl))))
                                                        (Cons
                                                          (eq
                                                            (got 307
                                                              post
                                                              "http:h")
                                                            (Some
                                                              (Err (BadUrl))))
                                                          (Cons
                                                            (eq
                                                              (got 307
                                                                (HttpRequest
                                                                  "GET"
                                                                  u
                                                                  auth
                                                                  #x"")
                                                                "https://h:80/x")
                                                              (Some
                                                                (Ok
                                                                  (HttpRequest
                                                                    "GET"
                                                                    (HttpsUrl
                                                                      "h"
                                                                      80
                                                                      "/x"
                                                                      "")
                                                                    (Cons
                                                                      (Pair "X"
                                                                        "1")
                                                                      (Nil))
                                                                    #x""))))
                                                            (Cons
                                                              (eq
                                                                (got 303
                                                                  post
                                                                  "https://h/x")
                                                                (Some
                                                                  (Ok
                                                                    (HttpRequest
                                                                      "GET"
                                                                      (HttpsUrl
                                                                        "h"
                                                                        443
                                                                        "/x"
                                                                        "")
                                                                      (Cons
                                                                        (Pair
                                                                          "X"
                                                                          "1")
                                                                        (Nil))
                                                                      #x""))))
                                                              (Cons
                                                                (eq
                                                                  (got 307
                                                                    (HttpRequest
                                                                      "GET"
                                                                      su
                                                                      auth
                                                                      #x"")
                                                                    "/x")
                                                                  (Some
                                                                    (Ok
                                                                      (HttpRequest
                                                                        "GET"
                                                                        (HttpsUrl
                                                                          "h"
                                                                          443
                                                                          "/x"
                                                                          "")
                                                                        auth
                                                                        #x""))))
                                                                (Cons
                                                                  (eq
                                                                    (got 302
                                                                      (HttpRequest
                                                                        "GET"
                                                                        su
                                                                        auth
                                                                        #x"")
                                                                      "https://h:443/x")
                                                                    (Some
                                                                      (Ok
                                                                        (HttpRequest
                                                                          "GET"
                                                                          (HttpsUrl
                                                                            "h"
                                                                            443
                                                                            "/x"
                                                                            "")
                                                                          auth
                                                                          #x""))))
                                                                  (Cons
                                                                    (eq
                                                                      (got 302
                                                                        (HttpRequest
                                                                          "GET"
                                                                          su
                                                                          auth
                                                                          #x"")
                                                                        "//h/y")
                                                                      (Some
                                                                        (Ok
                                                                          (HttpRequest
                                                                            "GET"
                                                                            (HttpsUrl
                                                                              "h"
                                                                              443
                                                                              "/y"
                                                                              "")
                                                                            auth
                                                                            #x""))))
                                                                    (Cons
                                                                      (eq
                                                                        (got 308
                                                                          (HttpRequest
                                                                            "PUT"
                                                                            su
                                                                            auth
                                                                            #x"6869")
                                                                          "https://h:8443/x")
                                                                        (Some
                                                                          (Ok
                                                                            (HttpRequest
                                                                              "PUT"
                                                                              (HttpsUrl
                                                                                "h"
                                                                                8443
                                                                                "/x"
                                                                                "")
                                                                              (Cons
                                                                                (Pair
                                                                                  "X"
                                                                                  "1")
                                                                                (Nil))
                                                                              #x"6869"))))
                                                                      (Cons
                                                                        (eq
                                                                          (got
                                                                            301
                                                                            (HttpRequest
                                                                              "GET"
                                                                              su
                                                                              auth
                                                                              #x"")
                                                                            "http://h/x")
                                                                          (Some
                                                                            (Err
                                                                              (InsecureRedirect))))
                                                                        (Cons
                                                                          (eq
                                                                            (got
                                                                              303
                                                                              (HttpRequest
                                                                                "POST"
                                                                                su
                                                                                hs
                                                                                #x"6869")
                                                                              "http://h:443/x")
                                                                            (Some
                                                                              (Err
                                                                                (InsecureRedirect))))
                                                                          (Cons
                                                                            (eq
                                                                              (got
                                                                                307
                                                                                (HttpRequest
                                                                                  "GET"
                                                                                  su
                                                                                  (Nil)
                                                                                  #x"")
                                                                                "HTTP://o/")
                                                                              (Some
                                                                                (Err
                                                                                  (InsecureRedirect))))
                                                                            (Cons
                                                                              (eq
                                                                                (got
                                                                                  302
                                                                                  (HttpRequest
                                                                                    "GET"
                                                                                    su
                                                                                    (Nil)
                                                                                    #x"")
                                                                                  "ftp://o/")
                                                                                (Some
                                                                                  (Err
                                                                                    (UnsupportedScheme))))
                                                                              (Cons
                                                                                (eq
                                                                                  (got
                                                                                    308
                                                                                    post
                                                                                    "/a b")
                                                                                  (Some
                                                                                    (Err
                                                                                      (BadUrl))))
                                                                                (Cons
                                                                                  (all
                                                                                    (fn (c)
                                                                                      (eq
                                                                                        (redirect
                                                                                          c
                                                                                          post
                                                                                          (loc
                                                                                            "/x"))
                                                                                        (None)))
                                                                                    (Cons
                                                                                      200
                                                                                      (Cons
                                                                                        300
                                                                                        (Cons
                                                                                          304
                                                                                          (Cons
                                                                                            305
                                                                                            (Cons
                                                                                              306
                                                                                              (Cons
                                                                                                309
                                                                                                (Cons
                                                                                                  201
                                                                                                  (Cons
                                                                                                    404
                                                                                                    (Cons
                                                                                                      3010
                                                                                                      (Nil)))))))))))
                                                                                  (Cons
                                                                                    (all
                                                                                      (fn (c)
                                                                                        (eq
                                                                                          (redirect
                                                                                            c
                                                                                            post
                                                                                            (Cons
                                                                                              (Pair
                                                                                                "X"
                                                                                                "/x")
                                                                                              (Nil)))
                                                                                          (None)))
                                                                                      (Cons
                                                                                        301
                                                                                        (Cons
                                                                                          302
                                                                                          (Cons
                                                                                            303
                                                                                            (Cons
                                                                                              307
                                                                                              (Cons
                                                                                                308
                                                                                                (Nil)))))))
                                                                                    (Nil)))))))))))))))))))))))))))))))))))))))))))
