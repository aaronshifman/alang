## #1 2026-11-25T00:00:00Z @e8d72af4dc87cf3a5b2e4b59568d77c457f0916ed3f9754cd1dd43a1925d6d7d.0
`(ht-union a b)`: every binding of a and b; on a key bound in both, b's value (with a's stored key). O(m) puts, m the size of b: put the smaller trie second when the choice is free.
