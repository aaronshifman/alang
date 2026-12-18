(namespace http.internal)
(def rfc-3986
  (fn (resolve bt pre)
    (match (url-parse bt)
      ((Ok b)
        (all (fn (x) x)
          (Cons
            (all
              (fn (p)
                (match p
                  ((Pair r s)
                    (eq (result-map url-show (resolve b r))
                      (Ok (string-append pre s))))))
              (Cons (Pair "g" "a/b/c/g")
                (Cons (Pair "./g" "a/b/c/g")
                  (Cons (Pair "g/" "a/b/c/g/")
                    (Cons (Pair "/g" "a/g")
                      (Cons (Pair "//g" "g/")
                        (Cons (Pair "?y" "a/b/c/d;p?y")
                          (Cons (Pair "g?y" "a/b/c/g?y")
                            (Cons (Pair "#s" "a/b/c/d;p?q")
                              (Cons (Pair "g#s" "a/b/c/g")
                                (Cons (Pair "g?y#s" "a/b/c/g?y")
                                  (Cons (Pair ";x" "a/b/c/;x")
                                    (Cons (Pair "g;x" "a/b/c/g;x")
                                      (Cons (Pair "g;x?y#s" "a/b/c/g;x?y")
                                        (Cons (Pair "" "a/b/c/d;p?q")
                                          (Cons (Pair "." "a/b/c/")
                                            (Cons (Pair "./" "a/b/c/")
                                              (Cons (Pair ".." "a/b/")
                                                (Cons (Pair "../" "a/b/")
                                                  (Cons (Pair "../g" "a/b/g")
                                                    (Cons (Pair "../.." "a/")
                                                      (Cons (Pair "../../" "a/")
                                                        (Cons
                                                          (Pair "../../g" "a/g")
                                                          (Cons
                                                            (Pair "../../../g"
                                                              "a/g")
                                                            (Cons
                                                              (Pair
                                                                "../../../../g"
                                                                "a/g")
                                                              (Cons
                                                                (Pair "/./g"
                                                                  "a/g")
                                                                (Cons
                                                                  (Pair "/../g"
                                                                    "a/g")
                                                                  (Cons
                                                                    (Pair "g."
                                                                      "a/b/c/g.")
                                                                    (Cons
                                                                      (Pair ".g"
                                                                        "a/b/c/.g")
                                                                      (Cons
                                                                        (Pair
                                                                          "g.."
                                                                          "a/b/c/g..")
                                                                        (Cons
                                                                          (Pair
                                                                            "..g"
                                                                            "a/b/c/..g")
                                                                          (Cons
                                                                            (Pair
                                                                              "./../g"
                                                                              "a/b/g")
                                                                            (Cons
                                                                              (Pair
                                                                                "./g/."
                                                                                "a/b/c/g/")
                                                                              (Cons
                                                                                (Pair
                                                                                  "g/./h"
                                                                                  "a/b/c/g/h")
                                                                                (Cons
                                                                                  (Pair
                                                                                    "g/../h"
                                                                                    "a/b/c/h")
                                                                                  (Cons
                                                                                    (Pair
                                                                                      "g;x=1/./y"
                                                                                      "a/b/c/g;x=1/y")
                                                                                    (Cons
                                                                                      (Pair
                                                                                        "g;x=1/../y"
                                                                                        "a/b/c/y")
                                                                                      (Cons
                                                                                        (Pair
                                                                                          "g?y/./x"
                                                                                          "a/b/c/g?y/./x")
                                                                                        (Cons
                                                                                          (Pair
                                                                                            "g?y/../x"
                                                                                            "a/b/c/g?y/../x")
                                                                                          (Cons
                                                                                            (Pair
                                                                                              "g#s/./x"
                                                                                              "a/b/c/g")
                                                                                            (Cons
                                                                                              (Pair
                                                                                                "g#s/../x"
                                                                                                "a/b/c/g")
                                                                                              (Cons
                                                                                                (Pair
                                                                                                  "//x:81/a/./b"
                                                                                                  "x:81/a/b")
                                                                                                (Cons
                                                                                                  (Pair
                                                                                                    "1g:x"
                                                                                                    "a/b/c/1g:x")
                                                                                                  (Cons
                                                                                                    (Pair
                                                                                                      "g/x:y"
                                                                                                      "a/b/c/g/x:y")
                                                                                                    (Cons
                                                                                                      (Pair
                                                                                                        "-:x"
                                                                                                        "a/b/c/-:x")
                                                                                                      (Cons
                                                                                                        (Pair
                                                                                                          "g?y:z"
                                                                                                          "a/b/c/g?y:z")
                                                                                                        (Cons
                                                                                                          (Pair
                                                                                                            ".:x"
                                                                                                            "a/b/c/.:x")
                                                                                                          (Cons
                                                                                                            (Pair
                                                                                                              "g//h"
                                                                                                              "a/b/c/g//h")
                                                                                                            (Cons
                                                                                                              (Pair
                                                                                                                ":x"
                                                                                                                "a/b/c/:x")
                                                                                                              (Cons
                                                                                                                (Pair
                                                                                                                  "/a//../b"
                                                                                                                  "a/a/b")
                                                                                                                (Cons
                                                                                                                  (Pair
                                                                                                                    "/"
                                                                                                                    "a/")
                                                                                                                  (Cons
                                                                                                                    (Pair
                                                                                                                      "?"
                                                                                                                      "a/b/c/d;p")
                                                                                                                    (Nil)))))))))))))))))))))))))))))))))))))))))))))))))))))
            (Cons
              (all
                (fn (p)
                  (match p
                    ((Pair r s)
                      (eq (result-map url-show (resolve b r)) (Ok s)))))
                (Cons (Pair "http://x/y/../z" "http://x/z")
                  (Cons (Pair "HTTP://x:81" "http://x:81/")
                    (Cons (Pair "http://x:443/" "http://x:443/")
                      (Cons (Pair "https://x/y/./z" "https://x/y/z")
                        (Cons (Pair "HTTPS://x:443" "https://x/")
                          (Cons (Pair "https://x:80/" "https://x:80/")
                            (Nil))))))))
              (Cons
                (all (fn (p) (match p ((Pair r e) (eq (resolve b r) (Err e)))))
                  (Cons (Pair "ftp://x" (UnsupportedScheme))
                    (Cons (Pair "g:h" (BadUrl))
                      (Cons (Pair "mailto:a" (BadUrl))
                        (Cons (Pair "a+b-c.d:x" (BadUrl))
                          (Cons (Pair "Z9://x" (UnsupportedScheme))
                            (Cons (Pair "a b" (BadUrl))
                              (Cons (Pair "?a b" (BadUrl))
                                (Cons (Pair "/a\tb" (BadUrl))
                                  (Cons (Pair "//" (BadUrl))
                                    (Cons (Pair "//u@h/" (BadUrl))
                                      (Cons (Pair "https:x" (BadUrl))
                                        (Cons (Pair "https://u@h/" (BadUrl))
                                          (Nil))))))))))))))
                (Nil))))))
      ((Err _) false))))
