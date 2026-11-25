## #1 2026-11-25T00:00:00Z @0089c3fb64eab9e2bbd12abbd03f4f88f33285aee70a1358b9b9c409b411cd0e.0
(map-update f m k) calls f once, with (Some v) when k is bound to v and (None) when it is not; (Some w) binds k to w, (None) removes k. map-put and map-remove are map-update with a constant f. O(log n).
