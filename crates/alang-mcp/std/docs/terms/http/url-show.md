## #1 2026-11-25T00:00:00Z @a4632c94a5eaf15551b36cd35c4319f97ff3c5d1739c1f34dbf24e3a28e38042.0
(url-show (HttpUrl h p path q)) is "http://h:p/path?q": the host in brackets when it has a ':', no ":p" when p is 80, no "?" when q is "". (url-show (HttpUrl "::1" 8080 "/a" "b")) is "http://[::1]:8080/a?b".
