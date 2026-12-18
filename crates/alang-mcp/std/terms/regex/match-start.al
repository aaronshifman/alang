(namespace regex)
(def match-start : (-> Match (! [] Int))
  (fn (m) (match m ((MatchOf _ a _ _ _) a))))
