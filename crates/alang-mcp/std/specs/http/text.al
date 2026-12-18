(namespace http)
(spec text : (forall (e) (-> Int String (! [] (ServerResponse e))))
  (prop examples
    (fn ()
      (resp-is (text 201 "é")
        201
        (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Nil))
        #x"c3a9")))
  (prop plain
    (fn (c s)
      (resp-is (text c s) c (text-type "text/plain") (string->bytes s)))))
