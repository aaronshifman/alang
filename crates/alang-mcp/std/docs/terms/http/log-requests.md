## #1 2026-11-25T00:00:00Z @a47e89dbfd4d1dcded78a979f65e435fa1fb78770d578753da53798dc1bb97de.0
(log-requests h) is h, printing one line per request to stderr once h has answered: "GET /a 200 3ms" (method, path without the query, status, milliseconds from the request reaching log-requests to h's answer, by now-ms). A Chunks body is sent later and is not counted. A request whose handler faults prints nothing here (the fault passes through): wrap recover inside it, (wrap log-requests recover), to log those as 500.

## #2 2026-11-25T00:00:00Z @a47e89dbfd4d1dcded78a979f65e435fa1fb78770d578753da53798dc1bb97de.0
io-shell: eprintln of the line and now-ms; the line is internal.log-line, which its spec covers. The result's row and its responses' rows gain io and async (a Chunks producer is passed through as it is). Tested over sockets with the server.
