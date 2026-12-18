(namespace http.internal)
(def route-key : (-> (List Seg)
                   (List String)
                   (! [exn]
                     (Option (Pair (List Int) (List (Pair String String))))))
  (fn (pat segs)
    (match pat
      ((Nil)
        (match segs
          ((Nil) (Some (Pair (Cons 1 (Nil)) (Nil))))
          ((Cons _ _) (None))))
      ((Cons p ps)
        (match p
          ((Rest n)
            (Some
              (Pair (append (map (fn (s) 1) segs) (Cons 0 (Nil)))
                (Cons (Pair n (join "/" segs)) (Nil)))))
          (_
            (match segs
              ((Nil) (None))
              ((Cons s ss)
                (match (match p
                         ((Lit l) (if (eq l s) (Some (Pair 3 (Nil))) (None)))
                         ((Param n) (Some (Pair 2 (Cons (Pair n s) (Nil)))))
                         ((Rest _) (None)))
                  ((None) (None))
                  ((Some (Pair r got))
                    (option-map
                      (fn (k)
                        (match k
                          ((Pair ks vs) (Pair (Cons r ks) (append got vs)))))
                      (route-key ps ss))))))))))))
