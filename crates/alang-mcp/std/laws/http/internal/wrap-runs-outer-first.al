(namespace http.internal)
(law wrap-runs-outer-first
  (fn ()
    (let ((req (make-request "GET" "/" (Nil) #x"")))
      (eq (resp-headers ((wrap (add "a") (add "b")) echo req))
        (Cons (Pair "Content-Type" "text/plain; charset=utf-8")
          (Cons (Pair "x-b" "1") (Cons (Pair "x-a" "1") (Nil))))))))
