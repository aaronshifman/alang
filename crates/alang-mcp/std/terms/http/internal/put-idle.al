(namespace http.internal)
(def put-idle : (forall (c)
                  (-> (List (Pair String c))
                    String
                    c
                    Int
                    (! [] (Pair (List (Pair String c)) (Option c)))))
  (fn (xs k c n)
    (if (< (length (filter (fn (p) (match p ((Pair j _) (eq j k)))) xs)) n)
      (Pair (Cons (Pair k c) xs) (None))
      (Pair xs (Some c)))))
