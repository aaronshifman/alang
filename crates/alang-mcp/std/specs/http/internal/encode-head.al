(namespace http.internal)
(spec encode-head : (-> Int (List (Pair String String)) (! [exn] Bytes))
  (prop examples
    (fn ()
      (all
        (fn (x)
          (match x
            ((Pair (Pair c hs) s) (eq (encode-head c hs) (string->bytes s)))))
        (Cons (Pair (Pair 200 (Nil)) "HTTP/1.1 200 OK\r\n\r\n")
          (Cons
            (Pair
              (Pair 404
                (Cons (Pair "Content-Type" "text/plain")
                  (Cons (Pair "X" "1") (Nil))))
              "HTTP/1.1 404 Not Found\r\nContent-Type: text/plain\r\nX: 1\r\n\r\n")
            (Cons (Pair (Pair 299 (Nil)) "HTTP/1.1 299 \r\n\r\n")
              (Cons (Pair (Pair 100 (Nil)) "HTTP/1.1 100 Continue\r\n\r\n")
                (Cons
                  (Pair (Pair 204 (Cons (Pair "X" "") (Nil)))
                    "HTTP/1.1 204 No Content\r\nX: \r\n\r\n")
                  (Nil)))))))))
  (prop parses-back
    (fn (n hs)
      (let ((c (+ 200 (below n 400)))
            (hs2
              (map
                (fn (p)
                  (match p
                    ((Pair k v)
                      (Pair (as-token k)
                        (string-append "<" (string-append (as-value v) ">"))))))
                (take 4 hs))))
        (eq (parse-response (encode-head c hs2) (response-parser "HEAD" 0))
          (HttpDone (HttpResponse c (reason c) hs2 #x"") #x""))))))
