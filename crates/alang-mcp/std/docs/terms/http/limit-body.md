## #1 2026-11-25T00:00:00Z @35cfd43bf191a789ad1cb10c948ee5c3db9d606a428a4e4b2c9b94dbd0429ec3.0
(limit-body n h) is h for a request whose body is at most n bytes; a longer one is answered with (text 413 "Content Too Large") without calling h. A negative n counts as 0. The server's max-body (server-opts) already refuses bodies over it while reading; limit-body sets a lower limit for some routes.
