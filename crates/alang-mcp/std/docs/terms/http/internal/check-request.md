## #1 2026-11-25T00:00:00Z @a667bcada8e4061ea269c91f04d9f7d7044923d246e32723a242c989dd491c0b.0
None when the request may be sent as print-request prints it, else (Some reason):
- its method and every header name are RFC 9110 tokens (one or more of the ASCII letters and digits and !#$%&'*+-.^_`|~);
- the url's host and port read back through addr-parse (host chars as std.net allows them, port 0..=65535), and its path and query hold no control byte, space or DEL;
- no header value holds a control char other than tab, or DEL (RFC 9110 §5.5; the response parser is laxer, refusing only CR, LF and NUL in what it reads).
print-request does not check; request does, and refuses with (BadRequest reason) before sending anything. For a request that passes, no line of internal.request-lines holds a CR or LF, and print-request is exactly those lines joined with CRLF, then CRLF CRLF and the body. The header part, internal.check-headers, is meant for response headers too.
