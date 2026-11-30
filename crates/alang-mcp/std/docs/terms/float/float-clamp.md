## #1 2026-11-25T00:00:00Z @ca3753c074907b1a05d0aed23d90b5260712a56fb367f3fce4c8ddab78672ec9.0
(float-clamp lo hi x) is (float-max lo (float-min x hi)): x limited to [lo, hi]. A NaN argument gives NaN; crossed bounds (hi < lo) give lo.
