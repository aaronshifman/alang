(namespace http.internal)
(spec req-framing : (-> Int
                      (List (Pair String String))
                      (! [exn] (Result Frame Int)))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair hs r) (eq (req-framing 9 hs) r))))
        (Cons (Pair (Nil) (Ok (Sized 0)))
          (Cons (Pair (Cons (Pair "X" "1") (Nil)) (Ok (Sized 0)))
            (Cons (Pair (cl "5") (Ok (Sized 5)))
              (Cons (Pair (cl "9") (Ok (Sized 9)))
                (Cons (Pair (cl "10") (Err 413))
                  (Cons (Pair (cl "99999999999999999999") (Err 413))
                    (Cons (Pair (cl "x") (Err 400))
                      (Cons (Pair (cl "") (Err 400))
                        (Cons (Pair (cl "-1") (Err 400))
                          (Cons (Pair (cl "2, 2") (Ok (Sized 2)))
                            (Cons (Pair (cl "1, 2") (Err 400))
                              (Cons
                                (Pair
                                  (Cons (Pair "content-length" "1") (cl "2"))
                                  (Err 400))
                                (Cons
                                  (Pair
                                    (Cons (Pair "content-length" "2") (cl "2"))
                                    (Ok (Sized 2)))
                                  (Cons (Pair chunked (Ok (ChunkLine 0)))
                                    (Cons
                                      (Pair
                                        (Cons
                                          (Pair "transfer-encoding"
                                            "gzip, Chunked")
                                          (Nil))
                                        (Ok (ChunkLine 0)))
                                      (Cons
                                        (Pair
                                          (Cons
                                            (Pair "Transfer-Encoding" "gzip")
                                            (Nil))
                                          (Err 501))
                                        (Cons
                                          (Pair
                                            (Cons
                                              (Pair "Transfer-Encoding"
                                                "chunked, gzip")
                                              (Nil))
                                            (Err 501))
                                          (Cons
                                            (Pair
                                              (Cons
                                                (Pair "Transfer-Encoding" "")
                                                (Nil))
                                              (Err 400))
                                            (Cons
                                              (Pair (append chunked (cl "1"))
                                                (Err 400))
                                              (Cons
                                                (Pair
                                                  (Cons
                                                    (Pair "content-length" "1")
                                                    chunked)
                                                  (Err 400))
                                                (Cons
                                                  (Pair
                                                    (Cons
                                                      (Pair "TRANSFER-ENCODING"
                                                        "")
                                                      (cl "1"))
                                                    (Err 400))
                                                  (Cons
                                                    (Pair
                                                      (Cons
                                                        (Pair
                                                          "Transfer-Encoding"
                                                          "gzip")
                                                        (cl "1"))
                                                      (Err 400))
                                                    (Nil)))))))))))))))))))))))))))
