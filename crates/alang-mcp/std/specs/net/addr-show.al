(namespace net)
(spec addr-show : (-> Addr (! [exn] String))
  (prop bracketed
    (fn (a b n)
      (let ((h (string-append a (string-append ":" b))))
        (eq (addr-show (NetAddr h n))
          (string-append "["
            (string-append h (string-append "]:" (from-int n))))))))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair a r) (eq (addr-show a) r))))
        (Cons (Pair (NetAddr "localhost" 8080) "localhost:8080")
          (Cons (Pair (NetAddr "1.2.3.4" 80) "1.2.3.4:80")
            (Cons (Pair (NetAddr "::1" 80) "[::1]:80")
              (Cons (Pair (NetAddr "h" 0) "h:0")
                (Cons (Pair (NetAddr "::" 65535) "[::]:65535") (Nil)))))))))
  (prop plain
    (fn (m n)
      (let ((h (replace ":" "-" (as-host m))))
        (eq (addr-show (NetAddr h n))
          (string-append h (string-append ":" (from-int n))))))))
