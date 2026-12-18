(namespace regex.internal)
(def to-match : (-> String
                  (List (Pair String Int))
                  (List Int)
                  (! [] (Option Match)))
  (fn (s names caps)
    (match caps
      ((Cons a (Cons b _)) (Some (MatchOf s a b (pairs caps) names)))
      (_ (None)))))
