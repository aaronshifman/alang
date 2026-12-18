(namespace hashtrie)
(data (HashTrie k v) (opaque) (generate-via ht-from-list) (canonical-via ht-to-sorted-list)
  (TrieOf Int (Option (TrieNode k v))))
