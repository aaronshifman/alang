## #1 2026-11-25T00:00:00Z @551edfa0f7406ccf1b3d20482b39409d335634c65c54f9b8eabb1b0e7fe4b3f1.0
`(hm-remove k m)`: unbinds k in m, in place; nothing happens when k is not bound. The slot becomes a tombstone that later puts reuse and the next rebuild clears. O(1) on average.
