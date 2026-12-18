(namespace regex.internal)
(def pairs : (-> (List Int) (! [] (List (Option (Pair Int Int)))))
  (fn (caps)
    (match caps
      ((Cons a (Cons b r))
        (Cons (if (< a 0) (None) (Some (Pair a b))) (pairs r)))
      (_ (Nil)))))
