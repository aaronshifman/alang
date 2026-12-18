(namespace hashtrie.internal)
(def collapse : (forall (k v)
                  (-> (List (Pair Int (TrieNode k v)))
                    (! [] (Option (TrieNode k v)))))
  (fn (cs)
    (match cs
      ((Nil) (None))
      ((Cons (Pair _ n) r)
        (match r
          ((Nil)
            (match n
              ((TrieBranch _) (Some (TrieBranch cs)))
              ((TrieLeaf _ _ _) (Some n))
              ((TrieBucket _ _) (Some n))))
          ((Cons _ _) (Some (TrieBranch cs))))))))
