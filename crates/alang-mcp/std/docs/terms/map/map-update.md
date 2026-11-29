## #1 2026-11-25T00:00:00Z @6696c5633ed1944462b3c01a82c9cd5de6868e0b019d60f07f6614edefa9f598.0
(map-update f k m) calls f once, with (Some v) when k is bound to v and (None) when it is not; (Some w) binds k to w, (None) removes k. map-put and map-remove are map-update with a constant f. O(log n).
