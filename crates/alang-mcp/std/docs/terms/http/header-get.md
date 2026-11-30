## #1 2026-11-25T00:00:00Z @d1801f0939d64d1de19249a94df88dbfc125aac9785280b6a207ebff851a0668.0
(header-get name headers) is the value of the first header named name, compared in ASCII case-insensitively ("content-type" finds "Content-Type"), or None. For a header that may come several times (Set-Cookie, say), filter the list yourself.
