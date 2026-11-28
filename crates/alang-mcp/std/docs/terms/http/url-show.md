## #1 2026-11-25T00:00:00Z @5266ee5c29f8e648e635bcb4a976da6e648be516bbd43b04203c24b406d5679a.0
(url-show (HttpUrl h p path q)) is "http://h:p/path?q": the host in brackets when it has a ':', no ":p" when p is 80, no "?" when q is "". (url-show (HttpUrl "::1" 8080 "/a" "b")) is "http://[::1]:8080/a?b".
