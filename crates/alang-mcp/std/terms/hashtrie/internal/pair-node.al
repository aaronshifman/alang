(namespace hashtrie.internal)
(def pair-node : (forall (k v)
                   (-> (List Int)
                     (TrieNode k v)
                     Int
                     (TrieNode k v)
                     Int
                     (! [] (TrieNode k v))))
  (fn (ms a ha b hb)
    (match ms
      ((Nil) (TrieBranch (Nil)))
      ((Cons _ rest)
        (let ((ca (chunk ha ms)) (cb (chunk hb ms)))
          (if (< ca cb)
            (TrieBranch (Cons (Pair ca a) (Cons (Pair cb b) (Nil))))
            (if (< cb ca)
              (TrieBranch (Cons (Pair cb b) (Cons (Pair ca a) (Nil))))
              (TrieBranch
                (Cons (Pair ca (pair-node rest a ha b hb)) (Nil))))))))))
