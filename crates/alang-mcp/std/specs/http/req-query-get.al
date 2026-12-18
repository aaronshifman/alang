(namespace http)
(spec req-query-get : (-> String ServerRequest (! [] (Option String)))
  (prop examples
    (fn ()
      (let ((r
              (make-request "GET"
                "/s?id=1&x=%41&id=3&e&ID=4"
                (Cons (Pair "id" "h") (Nil))
                #x"")))
        (all (fn (p) (match p ((Pair n want) (eq (req-query-get n r) want))))
          (Cons (Pair "id" (Some "1"))
            (Cons (Pair "x" (Some "A"))
              (Cons (Pair "e" (Some ""))
                (Cons (Pair "ID" (Some "4"))
                  (Cons (Pair "Id" (None))
                    (Cons (Pair "y" (None)) (Nil)))))))))))
  (prop first
    (fn (k v qs r)
      (eq (req-query-get k (req-with (Nil) (Cons (Pair k v) qs) (Nil) r))
        (Some v)))))
