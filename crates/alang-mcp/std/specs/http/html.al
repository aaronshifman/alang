(namespace http)
(spec html : (forall (e) (-> Int String (! [] (ServerResponse e))))
  (prop examples
    (fn ()
      (resp-is (html 200 "<p>")
        200
        (Cons (Pair "Content-Type" "text/html; charset=utf-8") (Nil))
        #x"3c703e")))
  (prop page
    (fn (c s)
      (resp-is (html c s) c (text-type "text/html") (string->bytes s)))))
