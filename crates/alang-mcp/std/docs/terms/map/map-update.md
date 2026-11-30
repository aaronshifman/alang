## #1 2026-11-25T00:00:00Z @00647a9082fc8b2329db42bdf12e639516ff1e665bcbd64f8c9206bb8ac20ec8.0
(map-update f k m) calls f once, with (Some v) when k is bound to v and (None) when it is not; (Some w) binds k to w, (None) removes k. map-put and map-remove are map-update with a constant f. O(log n).
