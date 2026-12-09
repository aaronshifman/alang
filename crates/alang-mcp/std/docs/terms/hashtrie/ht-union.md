## #1 2026-11-25T00:00:00Z @a58462063104d84f3d24ec1ef10e5467c21e5d554df849b2bfce138b0d2cbd71.0
`(ht-union a b)`: every binding of a and b; on a key bound in both, b's value (with a's stored key). O(m) puts, m the size of b: put the smaller trie second when the choice is free.
