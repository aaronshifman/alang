(namespace hashtrie.internal)
(def nodes-ok : (forall (v) (-> (hashtrie.Keys Int) (List Int) (Option Int) (List (Pair Int (TrieNode Int v))) (! [] Bool))) (fn (ks path prev cs) (match cs ((Nil) true) ((Cons (Pair c n) r) (if (match prev ((None) true) ((Some p) (< p c))) (if (node-ok ks (append path (Cons c (Nil))) n) (nodes-ok ks path (Some c) r) false) false)))))
