## #1 2026-11-25T00:00:00Z @682f28f4efef70c9d5395068ec19bf7c96e8f4d0636ae82378263dc33865c6da.0
(client-with max-redirects max-body pool-per-host) is a Client with these options and no idle connections. max-redirects <= 0 follows none (a redirect response is then (Err (TooManyRedirects))); a negative max-body counts as 0; pool-per-host <= 0 keeps no connection alive between requests.
