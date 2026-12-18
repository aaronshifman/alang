(namespace regex.internal)
(def digit-run : (-> (List Int) (List Int) (! [] (Pair (List Int) (List Int))))
  (fn (cs acc)
    (match cs
      ((Cons c r)
        (if (digit? c) (digit-run r (Cons c acc)) (Pair (reverse acc) cs)))
      ((Nil) (Pair (reverse acc) cs)))))
