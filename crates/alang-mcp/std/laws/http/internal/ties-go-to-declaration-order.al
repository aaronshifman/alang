(namespace http.internal)
(law ties-go-to-declaration-order
  (fn (w)
    (let ((s (string-append "/" (word w))))
      (eq
        (pick "GET"
          s
          (routes
            (Cons (route-get "/:a" (tag 1))
              (Cons (route-get "/:b" (tag 2)) (Nil)))))
        (Chose 0 (Cons (Pair "a" (word w)) (Nil)))))))
