(namespace http)
(spec json : (forall (e) (-> Int Json (! [exn] (ServerResponse e))))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons
          (resp-is
            (json 201
              (JObj
                (Cons (Pair "é" (JArr (Cons (JInt 1) (Cons (JNull) (Nil)))))
                  (Nil))))
            201
            (Cons (Pair "Content-Type" "application/json") (Nil))
            (string->bytes "{\"é\":[1,null]}"))
          (Cons (json-500 (json 200 (JFloat #inf)))
            (Cons (json-500 (json 200 (JFloat #nan))) (Nil)))))))
  (prop non-finite
    (fn (c x)
      (json-500
        (json c
          (JObj
            (Cons
              (Pair "a"
                (JArr (Cons (JInt 1) (Cons (JFloat (if x #nan #-inf)) (Nil)))))
              (Nil)))))))
  (prop printed
    (fn (c j)
      (match (json-print j)
        ((Ok t)
          (resp-is (json c j)
            c
            (Cons (Pair "Content-Type" "application/json") (Nil))
            (string->bytes t)))
        ((Err _) (json-500 (json c j)))))))
