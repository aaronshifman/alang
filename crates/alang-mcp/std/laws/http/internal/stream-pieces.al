(namespace http.internal)
(law stream-pieces
  (fn (c t xs)
    (resp-is (stream c t (pieces xs))
      c
      (Cons (Pair "Content-Type" t) (Nil))
      (fold bytes-append #x"" xs))))
