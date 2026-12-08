## #1 2026-11-25T00:00:00Z @5032eb86dc5c7e3a879c9103510af47bce999bc481adeae59cbd45ba94c83e18.0
`(hm-put k v m)`: binds k to v in m, in place, replacing any value k had; a key already bound keeps the stored key and changes only the value, as map-put does. O(1) on average, amortised over rebuilds.
