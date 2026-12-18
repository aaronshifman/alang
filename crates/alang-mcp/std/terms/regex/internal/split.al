(namespace regex.internal)
(def split : (-> Bool Int Int (! [] Inst))
  (fn (greedy a b) (if greedy (ISplit a b) (ISplit b a))))
