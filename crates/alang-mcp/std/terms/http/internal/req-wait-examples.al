(namespace http.internal)
(def req-wait-examples
  (fn (pr)
    (let ((at
            (fn (mb s want)
              (eq
                (feed-until pr
                  (Cons (string->bytes s) (Nil))
                  (request-parser 999 mb))
                want)))
          (post
            (fn (hs) (srv "POST" "/" "" (Cons (Pair "Host" "h") hs) #x"" 1)))
          (te
            "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n"))
      (Cons
        (at 99 "\r\n" (ReqNeedMore (ReqParser 999 99 #x"" (ReqHead 0 2 (Nil)))))
        (Cons
          (at 99
            "\r\nGE"
            (ReqNeedMore (ReqParser 999 99 #x"4745" (ReqHead 2 2 (Nil)))))
          (Cons
            (at 99
              "GET / HTTP/1.1\r\nHost: h"
              (ReqNeedMore
                (ReqParser 999
                  99
                  (string->bytes "Host: h")
                  (ReqHead 7
                    16
                    (Cons (string->bytes "GET / HTTP/1.1") (Nil))))))
            (Cons
              (at 99
                "GET / HTTP/1.1\r\nHost: h\r\n"
                (ReqNeedMore
                  (ReqParser 999
                    99
                    #x""
                    (ReqHead 0
                      25
                      (Cons (string->bytes "Host: h")
                        (Cons (string->bytes "GET / HTTP/1.1") (Nil)))))))
              (Cons
                (at 9
                  "POST / HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n"
                  (ReqContinue
                    (ReqParser 999
                      9
                      #x""
                      (ReqBody
                        (post (Cons (Pair "Expect" "100-continue") (cl "3")))
                        (Sized 3)
                        (Nil)
                        0))))
                (Cons
                  (at 99
                    "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 5\r\n\r\nhe"
                    (ReqNeedMore
                      (ReqParser 999
                        99
                        #x""
                        (ReqBody (post (cl "5"))
                          (Sized 3)
                          (Cons (Pair 0 #x"6865") (Nil))
                          0))))
                  (Cons
                    (at 99
                      (string-append te "5")
                      (ReqNeedMore
                        (ReqParser 999
                          99
                          #x"35"
                          (ReqBody (post chunked) (ChunkLine 1) (Nil) 0))))
                    (Cons
                      (at 99
                        (string-append te "5\r\nhe")
                        (ReqNeedMore
                          (ReqParser 999
                            99
                            #x""
                            (ReqBody (post chunked)
                              (ChunkData 3)
                              (Cons (Pair 0 #x"6865") (Nil))
                              2))))
                      (Cons
                        (at 99
                          (string-append te "1\r\na\r\n0\r\nX: 1\r\nY")
                          (ReqNeedMore
                            (ReqParser 999
                              99
                              #x"59"
                              (ReqBody (post chunked)
                                (Trailer 1 6)
                                (Cons (Pair 0 #x"61") (Nil))
                                1))))
                        (Nil)))))))))))))
