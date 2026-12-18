(namespace http.internal)
(def url-show-examples
  (fn (show)
    (all (fn (p) (match p ((Pair u s) (eq (show u) s))))
      (Cons (Pair (HttpUrl "h" 80 "/" "") "http://h/")
        (Cons (Pair (HttpUrl "::1" 8080 "/a" "b") "http://[::1]:8080/a?b")
          (Cons (Pair (HttpUrl "h" 81 "/x" "") "http://h:81/x")
            (Cons (Pair (HttpUrl "::" 80 "/" "q") "http://[::]/?q")
              (Cons (Pair (HttpUrl "h" 0 "/" "") "http://h:0/")
                (Cons (Pair (HttpUrl "h" 443 "/" "") "http://h:443/")
                  (Cons (Pair (HttpsUrl "h" 443 "/" "") "https://h/")
                    (Cons (Pair (HttpsUrl "h" 80 "/x" "q") "https://h:80/x?q")
                      (Cons
                        (Pair (HttpsUrl "::1" 8443 "/a" "b")
                          "https://[::1]:8443/a?b")
                        (Cons
                          (Pair (HttpsUrl "::1" 443 "/" "") "https://[::1]/")
                          (Nil))))))))))))))
