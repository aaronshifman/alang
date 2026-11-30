## #1 2026-11-25T00:00:00Z @e8d607ce89a7043b5840c10fabf09864a31bfb32ff5f9d2aa811e0b2f5007ac9.0
(url-show (HttpUrl h p path q)) is "http://h:p/path?q": the host in brackets when it has a ':', no ":p" when p is 80, no "?" when q is "". (url-show (HttpUrl "::1" 8080 "/a" "b")) is "http://[::1]:8080/a?b".
