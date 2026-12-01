(namespace http.internal)
(law timeout-keeps-chunks (fn (xs) (resp-is ((timeout-each 1000 (fn (req) (stream 200 "x/y" (pieces xs)))) (get "/")) 200 (Cons (Pair "Content-Type" "x/y") (Nil)) (fold bytes-append #x"" xs))))
