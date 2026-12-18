(namespace http.internal)
(def url-resolve-examples
  (fn (resolve)
    (all (fn (x) x)
      (Cons (rfc-3986 resolve "http://a/b/c/d;p?q" "http://")
        (Cons (rfc-3986 resolve "https://a/b/c/d;p?q" "https://")
          (Cons
            (eq (result-map url-show (resolve (HttpUrl "a" 80 "/" "") "g"))
              (Ok "http://a/g"))
            (Cons
              (eq (result-map url-show (resolve (HttpUrl "a" 80 "" "") "g"))
                (Ok "http://a/g"))
              (Cons
                (eq (result-map url-show (resolve (HttpUrl "a" 80 "/x" "") ""))
                  (Ok "http://a/x"))
                (Cons
                  (eq (resolve (HttpsUrl "a" 8443 "/x" "") "/y?z")
                    (Ok (HttpsUrl "a" 8443 "/y" "z")))
                  (Cons
                    (eq (resolve (HttpsUrl "a" 8443 "/x" "") "//b")
                      (Ok (HttpsUrl "b" 443 "/" "")))
                    (Cons
                      (eq (resolve (HttpsUrl "a" 443 "/x" "") "?q")
                        (Ok (HttpsUrl "a" 443 "/x" "q")))
                      (Cons
                        (eq (resolve (HttpUrl "a" 443 "/x" "") "//b:443/c")
                          (Ok (HttpUrl "b" 443 "/c" "")))
                        (Cons
                          (eq (resolve (HttpsUrl "a" 443 "/x" "") "http://a/x")
                            (Ok (HttpUrl "a" 80 "/x" "")))
                          (Nil))))))))))))))
