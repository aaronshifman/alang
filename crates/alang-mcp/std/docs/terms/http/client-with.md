## #1 2026-11-25T00:00:00Z @35a91215643e298b75311dbd7a4ce88e6e7c8b52c2ab99bc559a8df08a7e3074.0
(client-with max-redirects max-body pool-per-host) is a Client with these options and no idle connections. max-redirects <= 0 follows none (a redirect response is then (Err (TooManyRedirects))); a negative max-body counts as 0; pool-per-host <= 0 keeps no connection alive between requests.
