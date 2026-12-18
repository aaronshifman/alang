(namespace http.internal)
(def request-examples
  (fn ()
    (Cons
      (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Nil) #x"")
        "GET / HTTP/1.1\r\nHost: h\r\nConnection: keep-alive\r\n\r\n")
      (Cons
        (Pair
          (HttpRequest "POST"
            (HttpUrl "::1" 8080 "/a" "b")
            (Cons (Pair "X" "1") (Nil))
            #x"")
          "POST /a?b HTTP/1.1\r\nHost: [::1]:8080\r\nX: 1\r\nContent-Length: 0\r\nConnection: keep-alive\r\n\r\n")
        (Cons
          (Pair (HttpRequest "PUT" (HttpUrl "h" 81 "/p" "") (Nil) #x"6869")
            "PUT /p HTTP/1.1\r\nHost: h:81\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\nhi")
          (Cons
            (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Nil) #x"6869")
              "GET / HTTP/1.1\r\nHost: h\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\nhi")
            (Cons
              (Pair (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Nil) #x"21")
                "GET / HTTP/1.1\r\nHost: h\r\nContent-Length: 1\r\nConnection: keep-alive\r\n\r\n!")
              (Cons
                (Pair (HttpRequest "post" (HttpUrl "h" 80 "/" "") (Nil) #x"")
                  "post / HTTP/1.1\r\nHost: h\r\nConnection: keep-alive\r\n\r\n")
                (Cons
                  (Pair
                    (HttpRequest "POST"
                      (HttpUrl "h" 80 "/" "")
                      (Cons (Pair "connection" "close")
                        (Cons (Pair "HOST" "x")
                          (Cons (Pair "content-length" "9") (Nil))))
                      #x"61")
                    "POST / HTTP/1.1\r\nconnection: close\r\nHOST: x\r\nContent-Length: 1\r\n\r\na")
                  (Cons
                    (Pair
                      (HttpRequest "POST"
                        (HttpUrl "h" 80 "/" "")
                        (Cons (Pair "content-length" "01")
                          (Cons (Pair "X" "y") (Nil)))
                        #x"61")
                      "POST / HTTP/1.1\r\nHost: h\r\ncontent-length: 01\r\nX: y\r\nConnection: keep-alive\r\n\r\na")
                    (Cons
                      (Pair
                        (HttpRequest "GET"
                          (HttpUrl "h" 80 "/" "")
                          (Cons (Pair "Content-Length" "5") (Nil))
                          #x"")
                        "GET / HTTP/1.1\r\nHost: h\r\nContent-Length: 0\r\nConnection: keep-alive\r\n\r\n")
                      (Cons
                        (Pair
                          (HttpRequest "GET"
                            (HttpUrl "h" 80 "/" "")
                            (Cons (Pair "Content-Length" "") (Nil))
                            #x"")
                          "GET / HTTP/1.1\r\nHost: h\r\nContent-Length: 0\r\nConnection: keep-alive\r\n\r\n")
                        (Cons
                          (Pair
                            (HttpRequest "POST"
                              (HttpUrl "h" 80 "/" "")
                              (Cons (Pair "Transfer-Encoding" "chunked")
                                (Cons (Pair "Content-Length" "3") (Nil)))
                              #x"303d0a")
                            "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\nConnection: keep-alive\r\n\r\n0=\n")
                          (Cons
                            (Pair
                              (HttpRequest "POST"
                                (HttpUrl "h" 9 "/" "")
                                (Cons (Pair "content-length" "012")
                                  (Cons (Pair "X" "y") (Nil)))
                                #x"303132333435363738396162")
                              "POST / HTTP/1.1\r\nHost: h:9\r\ncontent-length: 012\r\nX: y\r\nConnection: keep-alive\r\n\r\n0123456789ab")
                            (Cons
                              (Pair
                                (HttpRequest "GET"
                                  (HttpUrl "h" 80 "/" "")
                                  (Cons (Pair "X" "1") (Nil))
                                  #x"")
                                "GET / HTTP/1.1\r\nHost: h\r\nX: 1\r\nConnection: keep-alive\r\n\r\n")
                              (Cons
                                (Pair
                                  (HttpRequest "PUT"
                                    (HttpUrl "h" 80 "/" "")
                                    (Cons (Pair "transfer-encoding" "chunked")
                                      (Nil))
                                    #x"")
                                  "PUT / HTTP/1.1\r\nHost: h\r\ntransfer-encoding: chunked\r\nConnection: keep-alive\r\n\r\n")
                                (Cons
                                  (Pair
                                    (HttpRequest "DELETE"
                                      (HttpUrl "h" 80 "/" "")
                                      (Cons (Pair "Content-Length" "0") (Nil))
                                      #x"")
                                    "DELETE / HTTP/1.1\r\nHost: h\r\nContent-Length: 0\r\nConnection: keep-alive\r\n\r\n")
                                  (Cons
                                    (Pair
                                      (HttpRequest "GET"
                                        (HttpsUrl "h" 443 "/" "")
                                        (Nil)
                                        #x"")
                                      "GET / HTTP/1.1\r\nHost: h\r\nConnection: keep-alive\r\n\r\n")
                                    (Cons
                                      (Pair
                                        (HttpRequest "GET"
                                          (HttpsUrl "h" 80 "/a" "b")
                                          (Nil)
                                          #x"")
                                        "GET /a?b HTTP/1.1\r\nHost: h:80\r\nConnection: keep-alive\r\n\r\n")
                                      (Cons
                                        (Pair
                                          (HttpRequest "GET"
                                            (HttpUrl "h" 443 "/" "")
                                            (Nil)
                                            #x"")
                                          "GET / HTTP/1.1\r\nHost: h:443\r\nConnection: keep-alive\r\n\r\n")
                                        (Cons
                                          (Pair
                                            (HttpRequest "PUT"
                                              (HttpsUrl "::1" 8443 "/p" "")
                                              (Nil)
                                              #x"6869")
                                            "PUT /p HTTP/1.1\r\nHost: [::1]:8443\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\nhi")
                                          (Nil))))))))))))))))))))))
