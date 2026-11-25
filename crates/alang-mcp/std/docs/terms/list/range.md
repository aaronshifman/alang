## #1 2026-11-25T00:00:00Z @fac0126feadd78fdc06fad7f8c3c13ce5a76e388fcf43e2d399b606019bde595.0
total: lo rises by one on every call and the recursion stops once lo >= hi, so there are max(0, hi - lo) calls. lo + 1 cannot overflow, since lo < hi on every recursive call.
