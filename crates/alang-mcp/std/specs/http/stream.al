(namespace http)
(spec stream : (forall (e)
                 (-> Int
                   String
                   (-> Unit (! [div exn | e] (Option Bytes)))
                   (! [] (ServerResponse e))))
  (prop empty
    (fn (c t)
      (resp-is (stream c t (fn () (None)))
        c
        (Cons (Pair "Content-Type" t) (Nil))
        #x"")))
  (prop examples
    (fn ()
      (resp-is (stream 200 "text/event-stream" (fn () (None)))
        200
        (Cons (Pair "Content-Type" "text/event-stream") (Nil))
        #x"")))
  (prop pieces
    (fn (c b)
      (let ((p (bytes-append #x"00" b)))
        (let ((r (stream c "x/y" (fn () (Some p)))))
          (if (eq (resp-status r) c)
            (if (eq (resp-headers r) (Cons (Pair "Content-Type" "x/y") (Nil)))
              (eq (first-pieces 3 r) (bytes-append p (bytes-append p p)))
              false)
            false))))))
