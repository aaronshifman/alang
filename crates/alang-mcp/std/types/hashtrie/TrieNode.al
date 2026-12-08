(namespace hashtrie)
(data (TrieNode k v) (opaque) (TrieLeaf Int k v) (TrieBucket Int (List (Pair k v))) (TrieBranch (List (Pair Int (TrieNode k v)))))
