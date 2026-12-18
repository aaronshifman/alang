(namespace http)
(spec req-header : (-> String ServerRequest (! [exn] (Option String)))
  (prop as-header-get
    (fn (n r) (eq (req-header n r) (header-get n (req-headers r)))))
  (prop examples
    (fn ()
      (let ((r
              (make-request "GET"
                "/"
                (Cons (Pair "Content-Type" "a")
                  (Cons (Pair "X" "1") (Cons (Pair "content-type" "b") (Nil))))
                #x"")))
        (all (fn (p) (match p ((Pair n want) (eq (req-header n r) want))))
          (Cons (Pair "content-type" (Some "a"))
            (Cons (Pair "CONTENT-TYPE" (Some "a"))
              (Cons (Pair "x" (Some "1"))
                (Cons (Pair "Y" (None)) (Cons (Pair "" (None)) (Nil))))))))))
  (prop first
    (fn (k v hs r)
      (let ((name (as-token k)))
        (eq
          (req-header (upper name)
            (req-with (Cons (Pair (lower name) v) hs) (Nil) (Nil) r))
          (Some v))))))
