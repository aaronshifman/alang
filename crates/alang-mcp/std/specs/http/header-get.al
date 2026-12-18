(namespace http)
(spec header-get : (-> String
                     (List (Pair String String))
                     (! [exn] (Option String)))
  (prop examples
    (fn ()
      (let ((hs
              (Cons (Pair "Content-Type" "a")
                (Cons (Pair "X" "1") (Cons (Pair "content-type" "b") (Nil))))))
        (all (fn (p) (match p ((Pair n r) (eq (header-get n hs) r))))
          (Cons (Pair "content-type" (Some "a"))
            (Cons (Pair "CONTENT-TYPE" (Some "a"))
              (Cons (Pair "x" (Some "1"))
                (Cons (Pair "Y" (None))
                  (Cons (Pair "" (None))
                    (Cons (Pair "Content-Typ" (None)) (Nil)))))))))))
  (prop first
    (fn (a b hs)
      (eq (header-get (upper a) (Cons (Pair (lower a) b) hs)) (Some b))))
  (prop skips
    (fn (a b hs)
      (let ((k (string-append "x-" a)))
        (eq (header-get k (Cons (Pair (string-append "y-" a) b) hs))
          (header-get k hs))))))
