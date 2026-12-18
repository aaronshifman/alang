(namespace http.internal)
(def req-query-examples
  (fn (pr split)
    (let ((ok (fn (s want) (req-parses pr split 999 99 s want)))
          (got
            (fn (path q qs)
              (ReqDone
                (SrvRequest "GET" path q qs host-h #x"" (Pair "" 0) 1 (Nil))
                #x"")))
          (line
            (fn (t)
              (string-append "GET "
                (string-append t " HTTP/1.1\r\nHost: h\r\n\r\n")))))
      (Cons
        (ok (line "/p?a=1&b=%20x+y&&c")
          (got "/p"
            "a=1&b=%20x+y&&c"
            (Cons (Pair "a" "1")
              (Cons (Pair "b" " x y") (Cons (Pair "c" "") (Nil))))))
        (Cons
          (ok (line "/p?k=%zz")
            (got "/p" "k=%zz" (Cons (Pair "k" "%zz") (Nil))))
          (Cons
            (ok (line "/p?k=%C3%A9")
              (got "/p" "k=%C3%A9" (Cons (Pair "k" "é") (Nil))))
            (Cons (ok (line "/a%20b+c") (got "/a%20b+c" "" (Nil))) (Nil))))))))
