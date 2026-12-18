(namespace bytes.internal)
(def pairs : (-> (List Bytes) (! [] (List Bytes)))
  (fn (bs)
    (match bs
      ((Nil) (Nil))
      ((Cons a r)
        (match r
          ((Nil) bs)
          ((Cons b rest) (Cons (bytes-append a b) (pairs rest))))))))
