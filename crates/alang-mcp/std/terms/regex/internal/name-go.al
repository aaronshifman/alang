(namespace regex.internal)
(def name-go : (-> Int
                 (List (Pair Int Int))
                 (List Int)
                 (! [exn]
                   (Result (Pair String (List (Pair Int Int))) RegexError)))
  (fn (at cs acc)
    (match cs
      ((Nil) (err at "missing > after the group name"))
      ((Cons (Pair at1 c) r)
        (if (eq c 62)
          (match acc
            ((Nil) (err at1 "empty group name"))
            ((Cons _ _)
              (Ok (Pair (from-chars (map int->char (reverse acc))) r))))
          (if (word? c)
            (match acc
              ((Nil)
                (if (digit? c)
                  (err at1 "a group name starts with a letter or _")
                  (name-go at r (Cons c acc))))
              ((Cons _ _) (name-go at r (Cons c acc))))
            (err at1 "a group name holds letters, digits and _ only")))))))
