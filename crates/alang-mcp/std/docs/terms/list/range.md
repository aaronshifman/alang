## #1 2026-11-25T00:00:00Z @1d2b1dc9292ba05e9ea03c80224fedd3bb38018cb2e71f009f6d507bb1373c11.0
total: lo rises by one on every call and the recursion stops once lo >= hi, so there are max(0, hi - lo) calls. lo + 1 cannot overflow, since lo < hi on every recursive call.
