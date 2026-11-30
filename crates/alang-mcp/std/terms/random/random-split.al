(namespace random)
(def random-split : (-> Gen (! [exn] (Pair Gen Gen))) (fn (g) (match (next g) ((Pair a g2) (match (next g2) ((Pair b _) (Pair (GenState a) (GenState b))))))))
