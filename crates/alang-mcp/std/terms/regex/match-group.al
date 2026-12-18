(namespace regex)
(def match-group : (-> Int Match (! [exn] (Option String)))
  (fn (i m)
    (match m
      ((MatchOf s _ _ groups _)
        (match (nth i groups)
          ((Some (Some (Pair a b))) (Some (substring a b s)))
          (_ (None)))))))
