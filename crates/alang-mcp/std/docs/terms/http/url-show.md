## #1 2026-11-25T00:00:00Z @e2cc1cad14c0cd4e1f77788bf2208256f22b09630a7c10f8f6c4985914a06026.0
(url-show (HttpUrl h p path q)) is "http://h:p/path?q": the host in brackets when it has a ':', no ":p" when p is 80, no "?" when q is "". (url-show (HttpUrl "::1" 8080 "/a" "b")) is "http://[::1]:8080/a?b".
