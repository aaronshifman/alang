(namespace regex.internal)
(def upto-brace : (-> (List Int)
                    (List Int)
                    (! [exn] (Option (Pair String (List Int)))))
  (fn (cs acc)
    (match cs
      ((Cons c r)
        (if (eq c 125)
          (match acc
            ((Nil) (None))
            ((Cons _ _) (Some (Pair (text (reverse acc)) r))))
          (if (word? c) (upto-brace r (Cons c acc)) (None))))
      ((Nil) (None)))))
