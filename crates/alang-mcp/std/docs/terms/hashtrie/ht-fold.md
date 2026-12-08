## #1 2026-11-25T00:00:00Z @8353ce03f9182c2ae4a3582012a7a5c6b5556686699923393bfeb3cd7745f9ba.0
`(ht-fold f acc t)`: f called as (f acc k v) on every binding, in trie order (by mixed hash, unspecified; not key order). For key order, fold over ht-to-sorted-list.
