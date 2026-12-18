(namespace regex)
(def match-named : (-> String Match (! [exn] (Option String)))
  (fn (name m)
    (match m
      ((MatchOf _ _ _ _ names)
        (match (find (fn (p) (match p ((Pair k _) (eq k name)))) names)
          ((Some (Pair _ g)) (match-group g m))
          ((None) (None)))))))
