## #1 2026-11-25T00:00:00Z @c64e06b11a0a74c589b8b185cf33674eaebe39f11607778adc61457f60fcf203.0
(header-get headers name) is the value of the first header named name, compared in ASCII case-insensitively ("content-type" finds "Content-Type"), or None. For a header that may come several times (Set-Cookie, say), filter the list yourself.
