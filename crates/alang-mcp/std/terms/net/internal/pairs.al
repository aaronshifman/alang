(namespace net.internal)
(def pairs
  (fn (bs)
    (match bs
      ((Cons a (Cons b r)) (Cons (bytes-append a b) (pairs r)))
      (_ bs))))
