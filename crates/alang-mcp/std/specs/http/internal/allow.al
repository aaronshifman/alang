(namespace http.internal)
(spec allow : (-> (List String) (! [exn] (List String)))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair ms r) (eq (allow ms) r))))
        (Cons (Pair (Nil) (Nil))
          (Cons (Pair (Cons "POST" (Nil)) (Cons "POST" (Nil)))
            (Cons
              (Pair (Cons "POST" (Cons "GET" (Cons "POST" (Nil))))
                (Cons "GET" (Cons "HEAD" (Cons "POST" (Nil)))))
              (Cons
                (Pair (Cons "GET" (Cons "HEAD" (Nil)))
                  (Cons "GET" (Cons "HEAD" (Nil))))
                (Cons (Pair (Cons "HEAD" (Nil)) (Cons "HEAD" (Nil)))
                  (Cons (Pair (Cons "get" (Nil)) (Cons "get" (Nil)))
                    (Cons
                      (Pair (Cons "PUT" (Cons "DELETE" (Cons "PUT" (Nil))))
                        (Cons "DELETE" (Cons "PUT" (Nil))))
                      (Nil)))))))))))
  (prop sorted (fn (ms) (let ((a (allow ms))) (eq a (dedup (sort a)))))))
