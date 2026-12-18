(namespace http.internal)
(spec query-pairs : (-> String (! [exn] (List (Pair String String))))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair q r) (eq (query-pairs q) r))))
        (Cons (Pair "" (Nil))
          (Cons
            (Pair "a=1&b=%20x+y&&c"
              (Cons (Pair "a" "1")
                (Cons (Pair "b" " x y") (Cons (Pair "c" "") (Nil)))))
            (Cons (Pair "&&" (Nil))
              (Cons (Pair "=v" (Cons (Pair "" "v") (Nil)))
                (Cons (Pair "k=" (Cons (Pair "k" "") (Nil)))
                  (Cons (Pair "a=b=c" (Cons (Pair "a" "b=c") (Nil)))
                    (Cons (Pair "%3D=%26" (Cons (Pair "=" "&") (Nil)))
                      (Cons (Pair "a+b=c+d" (Cons (Pair "a b" "c d") (Nil)))
                        (Cons (Pair "k=%zz" (Cons (Pair "k" "%zz") (Nil)))
                          (Cons
                            (Pair "x&y=%C3%A9"
                              (Cons (Pair "x" "") (Cons (Pair "y" "é") (Nil))))
                            (Cons
                              (Pair "x+y&z"
                                (Cons (Pair "x y" "")
                                  (Cons (Pair "z" "") (Nil))))
                              (Nil)))))))))))))))
  (prop plain
    (fn (ps)
      (let ((qs
              (map
                (fn (p)
                  (match p
                    ((Pair k v)
                      (Pair (string-append "k" (as-word k)) (as-word v)))))
                ps)))
        (eq
          (query-pairs
            (join "&"
              (map
                (fn (p)
                  (match p
                    ((Pair k v) (string-append k (string-append "=" v)))))
                qs)))
          qs)))))
