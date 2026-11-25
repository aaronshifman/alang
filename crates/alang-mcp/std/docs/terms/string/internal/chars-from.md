## #1 2026-11-25T00:00:00Z @e453e19119e96c79dc59e33b5067df42c7b73cd924d19674d57ff47cda09c0e5.0
total: i rises on every call by the UTF-8 width of the char at i, which is at least 1, and the recursion stops once i >= (string-length s); i + width cannot overflow, since i < (string-length s). An i inside a char makes string-char-at fail (exn), never loop; chars only passes 0.
