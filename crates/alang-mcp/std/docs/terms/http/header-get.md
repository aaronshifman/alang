## #1 2026-11-25T00:00:00Z @1602873181c79abb5fe0f68ae12de695e63e7da6e22639883f666dca48725618.0
(header-get name headers) is the value of the first header named name, compared in ASCII case-insensitively ("content-type" finds "Content-Type"), or None. For a header that may come several times (Set-Cookie, say), filter the list yourself.
