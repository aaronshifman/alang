(namespace http.internal)
(spec take-idle : (forall (c)
                    (-> (List (Pair String c))
                      String
                      (! [] (Pair (List (Pair String c)) (Option c)))))
  (prop absent
    (fn (xs)
      (let ((ys
              (map
                (fn (p) (match p ((Pair k v) (Pair (string-append "x" k) v))))
                xs)))
        (eq (take-idle ys "y") (Pair ys (None))))))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair (Pair xs k) r) (eq (take-idle xs k) r))))
        (Cons (Pair (Pair (Nil) "a") (Pair (Nil) (None)))
          (Cons
            (Pair
              (Pair
                (Cons (Pair "a" 1)
                  (Cons (Pair "b" 2) (Cons (Pair "a" 3) (Nil))))
                "a")
              (Pair (Cons (Pair "b" 2) (Cons (Pair "a" 3) (Nil))) (Some 1)))
            (Cons
              (Pair
                (Pair
                  (Cons (Pair "a" 1)
                    (Cons (Pair "b" 2) (Cons (Pair "a" 3) (Nil))))
                  "b")
                (Pair (Cons (Pair "a" 1) (Cons (Pair "a" 3) (Nil))) (Some 2)))
              (Cons
                (Pair (Pair (Cons (Pair "a" 1) (Nil)) "b")
                  (Pair (Cons (Pair "a" 1) (Nil)) (None)))
                (Nil))))))))
  (prop first
    (fn (xs k v zs)
      (let ((ys (filter (fn (p) (match p ((Pair j _) (not (eq j k))))) xs)))
        (eq (take-idle (append ys (Cons (Pair k v) zs)) k)
          (Pair (append ys zs) (Some v)))))))
