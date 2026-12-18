(namespace http.internal)
(def encode-head : (-> Int (List (Pair String String)) (! [exn] Bytes))
  (fn (c hs)
    (string->bytes
      (string-append
        (join ""
          (map (fn (l) (string-append l "\r\n"))
            (Cons
              (string-append "HTTP/1.1 "
                (string-append (from-int c) (string-append " " (reason c))))
              (map
                (fn (p)
                  (match p
                    ((Pair k v) (string-append k (string-append ": " v)))))
                hs))))
        "\r\n"))))
