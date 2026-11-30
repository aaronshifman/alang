## #1 2026-11-25T00:00:00Z @52d6d7b29d29776551446880e67894cddab8360cb44744b935923cf1bbdbae90.0
total: count falls by one on every call and the recursion stops once count <= 0, so there are max(0, count) calls, whatever i and step are (i + step may wrap, but it never decides when to stop).
