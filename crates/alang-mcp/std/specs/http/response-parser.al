(namespace http)
(spec response-parser : (-> String Int (! [] HttpParser))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair (Pair m k) r) (eq (response-parser m k) r))))
        (Cons
          (Pair (Pair "GET" 5)
            (HttpParser false 5 65536 #x"" (Head 0 0 (Nil) 0)))
          (Cons
            (Pair (Pair "HEAD" 0)
              (HttpParser true 0 65536 #x"" (Head 0 0 (Nil) 0)))
            (Cons
              (Pair (Pair "head" 7)
                (HttpParser false 7 65536 #x"" (Head 0 0 (Nil) 0)))
              (Cons
                (Pair (Pair "POST" -3)
                  (HttpParser false 0 65536 #x"" (Head 0 0 (Nil) 0)))
                (Cons
                  (Pair (Pair "GET" 1)
                    (HttpParser false 1 65536 #x"" (Head 0 0 (Nil) 0)))
                  (Nil))))))))))
