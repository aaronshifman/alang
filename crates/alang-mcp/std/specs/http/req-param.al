(namespace http)
(spec req-param : (-> String ServerRequest (! [] (Option String)))
  (prop examples
    (fn ()
      (let ((r
              (req-with (Cons (Pair "id" "h") (Nil))
                (Cons (Pair "id" "q") (Nil))
                (Cons (Pair "id" "1")
                  (Cons (Pair "x" "2") (Cons (Pair "id" "3") (Nil))))
                (make-request "GET" "/" (Nil) #x""))))
        (all (fn (p) (match p ((Pair n want) (eq (req-param n r) want))))
          (Cons (Pair "id" (Some "1"))
            (Cons (Pair "x" (Some "2"))
              (Cons (Pair "ID" (None))
                (Cons (Pair "y" (None)) (Cons (Pair "" (None)) (Nil))))))))))
  (prop first
    (fn (k v ps r)
      (eq (req-param k (req-with (Nil) (Nil) (Cons (Pair k v) ps) r))
        (Some v)))))
