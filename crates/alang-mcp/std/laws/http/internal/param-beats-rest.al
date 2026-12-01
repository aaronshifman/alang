(namespace http.internal)
(law param-beats-rest (fn (w first) (let ((s (word w)) (r (two first (route-get "/:p" (tag 1)) (route-get "/*r" (tag 2))))) (if (eq (pick "GET" (string-append "/" s) r) (Chose (at first 0) (Cons (Pair "p" s) (Nil)))) (eq (pick "GET" (string-append "/" (string-append s "/x")) r) (Chose (at first 1) (Cons (Pair "r" (string-append s "/x")) (Nil)))) false))))
