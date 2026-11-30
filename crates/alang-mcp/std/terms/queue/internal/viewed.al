(namespace queue.internal)
(def viewed : (forall (a) (-> (Option (Pair a (Queue a))) (! [] (Option (Pair a (List a)))))) (fn (o) (option-map (fn (p) (match p ((Pair x q) (Pair x (queue-to-list q))))) o)))
