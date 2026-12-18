(namespace http.internal)
(def take-idle : (forall (c)
                   (-> (List (Pair String c))
                     String
                     (! [] (Pair (List (Pair String c)) (Option c)))))
  (fn (xs k)
    (match xs
      ((Nil) (Pair xs (None)))
      ((Cons (Pair j c) r)
        (if (eq j k)
          (Pair r (Some c))
          (match (take-idle r k)
            ((Pair r2 got) (Pair (Cons (Pair j c) r2) got))))))))
