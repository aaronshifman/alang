## #1 2026-11-25T00:00:00Z @36b621089ce4d28e8a68af92f1c8384b1ef249c6216233a5f7c1554e4cf3ab0f.0
total: i rises on every call by the UTF-8 width of the char at i, which is at least 1, and the recursion stops once i >= (string-length s); i + width cannot overflow, since i < (string-length s). An i inside a char makes string-char-at fail (exn), never loop; chars only passes 0.
