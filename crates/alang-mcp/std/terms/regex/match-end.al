(namespace regex)
(def match-end : (-> Match (! [] Int))
  (fn (m) (match m ((MatchOf _ _ b _ _) b))))
