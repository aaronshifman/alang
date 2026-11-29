## #1 2026-11-25T00:00:00Z @bfa1b858fbfeda3aa3551cca2e78fd52e44d8cf521e49cd4c2f650c8dc0f0b28.0
(header-get headers name) is the value of the first header named name, compared in ASCII case-insensitively ("content-type" finds "Content-Type"), or None. For a header that may come several times (Set-Cookie, say), filter the list yourself.
