(namespace regex.internal)
(def reference : (-> (List Int) (! [exn] (Option (Pair String (List Int))))) (fn (cs) (match cs ((Cons c r) (if (digit? c) (match (digit-run cs (Nil)) ((Pair ds rest) (Some (Pair (text ds) rest)))) (if (eq c 123) (upto-brace r (Nil)) (None)))) ((Nil) (None)))))
