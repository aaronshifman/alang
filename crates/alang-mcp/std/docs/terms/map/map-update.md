## #1 2026-11-25T00:00:00Z @e4401287a34a8829ceecbd419014fde8392462d79d659f7f8ba9e3b257cb1fe2.0
(map-update f m k) calls f once, with (Some v) when k is bound to v and (None) when it is not; (Some w) binds k to w, (None) removes k. map-put and map-remove are map-update with a constant f. O(log n).
