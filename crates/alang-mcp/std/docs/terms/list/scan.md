## #1 2026-11-25T00:00:00Z @2adb51c80dc3feda2541644df94d8c5438bdcbb0fded06a97daed1a8e5593dc7.0
(scan f z xs) is z, (f z x1), (f (f z x1) x2), …: it includes the initial value, so it has (length xs) + 1 elements, and its last is (fold f z xs).
