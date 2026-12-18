(namespace http.internal)
(def content-type-examples
  (fn (ct)
    (all (fn (x) (match x ((Pair s r) (eq (ct s) r))))
      (Cons (Pair "a.html" "text/html; charset=utf-8")
        (Cons (Pair "a.htm" "text/html; charset=utf-8")
          (Cons (Pair "d/s.css" "text/css; charset=utf-8")
            (Cons (Pair "a.js" "text/javascript; charset=utf-8")
              (Cons (Pair "a.mjs" "text/javascript; charset=utf-8")
                (Cons (Pair "a.json" "application/json")
                  (Cons (Pair "a.txt" "text/plain; charset=utf-8")
                    (Cons (Pair "a.svg" "image/svg+xml")
                      (Cons (Pair "a.png" "image/png")
                        (Cons (Pair "a.jpg" "image/jpeg")
                          (Cons (Pair "a.jpeg" "image/jpeg")
                            (Cons (Pair "a.gif" "image/gif")
                              (Cons (Pair "a.webp" "image/webp")
                                (Cons (Pair "a.ico" "image/x-icon")
                                  (Cons (Pair "a.wasm" "application/wasm")
                                    (Cons
                                      (Pair "A.HTML" "text/html; charset=utf-8")
                                      (Cons
                                        (Pair "x.tar.gz"
                                          "application/octet-stream")
                                        (Cons
                                          (Pair "html"
                                            "application/octet-stream")
                                          (Cons
                                            (Pair ".css"
                                              "application/octet-stream")
                                            (Cons
                                              (Pair "css.d/x"
                                                "application/octet-stream")
                                              (Cons
                                                (Pair "a.png.txt"
                                                  "text/plain; charset=utf-8")
                                                (Cons
                                                  (Pair "a."
                                                    "application/octet-stream")
                                                  (Nil))))))))))))))))))))))))))
