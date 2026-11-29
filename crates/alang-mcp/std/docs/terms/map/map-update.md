## #1 2026-11-25T00:00:00Z @ca99290fffc76d1c3f39fcdde128203fd701c933c1a027992d0b3d2f06d14195.0
(map-update f k m) calls f once, with (Some v) when k is bound to v and (None) when it is not; (Some w) binds k to w, (None) removes k. map-put and map-remove are map-update with a constant f. O(log n).
