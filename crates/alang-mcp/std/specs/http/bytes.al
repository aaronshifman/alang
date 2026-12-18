(namespace http)
(spec bytes : (forall (e) (-> Int String Bytes (! [] (ServerResponse e))))
  (prop typed
    (fn (c t b)
      (resp-is (bytes c t b) c (Cons (Pair "Content-Type" t) (Nil)) b))))
