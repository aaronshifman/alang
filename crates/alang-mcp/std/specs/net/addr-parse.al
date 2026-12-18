(namespace net)
(spec addr-parse : (-> String (! [exn] (Option Addr)))
  (prop accepts
    (fn ()
      (all (fn (p) (match p ((Pair s r) (eq (addr-parse s) (Some r)))))
        (Cons (Pair "localhost:8080" (NetAddr "localhost" 8080))
          (Cons (Pair "1.2.3.4:80" (NetAddr "1.2.3.4" 80))
            (Cons (Pair "[::1]:80" (NetAddr "::1" 80))
              (Cons (Pair "h:0" (NetAddr "h" 0))
                (Cons (Pair "[h]:1" (NetAddr "h" 1))
                  (Cons (Pair "é:65535" (NetAddr "é" 65535))
                    (Cons (Pair "[fe80::1%en0]:443" (NetAddr "fe80::1%en0" 443))
                      (Nil)))))))))))
  (prop bad-host-char
    (fn (a b n c)
      (if (host-char? c)
        true
        (let ((h
                (string-append (as-host a)
                  (string-append (char->string c) (as-host b)))))
          (eq
            (addr-parse
              (string-append "["
                (string-append h
                  (string-append "]:" (from-int (below n 65536))))))
            (None))))))
  (prop bad-port
    (fn (m n)
      (let ((h (as-host m)))
        (eq (addr-parse (addr-show (NetAddr h (+ 65536 (below n 1000000)))))
          (None)))))
  (prop rejects
    (fn ()
      (all (fn (s) (eq (addr-parse s) (None)))
        (Cons ""
          (Cons "h"
            (Cons "h:"
              (Cons ":80"
                (Cons "h:65536"
                  (Cons "h:-1"
                    (Cons "h:+1"
                      (Cons "::1:80"
                        (Cons "[::1]"
                          (Cons "[::1:80"
                            (Cons "a b:1"
                              (Cons "[]:80"
                                (Cons "[::1]80"
                                  (Cons "[::1]x:80"
                                    (Cons "[a[b]:1"
                                      (Cons "a]b:1"
                                        (Cons "h:1:2"
                                          (Cons "h:8 0"
                                            (Cons "a\tb:1"
                                              (Nil)))))))))))))))))))))))
  (prop round-trip
    (fn (m n)
      (let ((a (NetAddr (as-host m) (below n 65536))))
        (eq (addr-parse (addr-show a)) (Some a)))))
  (prop unbracketed-colon
    (fn (a b n)
      (let ((h (string-append (as-host a) (string-append ":" (as-host b)))))
        (eq
          (addr-parse
            (string-append h (string-append ":" (from-int (below n 65536)))))
          (None))))))
