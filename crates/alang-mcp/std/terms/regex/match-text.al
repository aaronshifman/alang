(namespace regex)
(def match-text : (-> Match (! [exn] String))
  (fn (m) (match m ((MatchOf s a b _ _) (substring a b s)))))
