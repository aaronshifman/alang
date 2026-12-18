(namespace http)
(spec server-opts : (-> Int Int Int Int Int (! [] ServerOpts))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons
          (eq (server-opts 1024 2048 200 100 2)
            (ServerOpts 1024 2048 200 100 2))
          (Cons (eq (server-opts 1 2 3 4 0) (ServerOpts 1 2 3 4 1))
            (Cons (eq (server-opts 1 2 3 4 -5) (ServerOpts 1 2 3 4 1))
              (Nil)))))))
  (prop fields
    (fn (a b c d k)
      (eq (server-opts a b c d k) (ServerOpts a b c d (max 1 k))))))
