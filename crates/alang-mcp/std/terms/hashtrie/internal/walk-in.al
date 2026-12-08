(namespace hashtrie.internal)
(def walk-in : (forall (k v) (-> (List (Pair Int (TrieNode k v))) (List (Pair k v)) (! [] (List (Pair k v))))) (fn (cs acc) (match cs ((Nil) acc) ((Cons (Pair _ n) r) (walk n (walk-in r acc))))))
