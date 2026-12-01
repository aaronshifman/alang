## #1 2026-11-25T00:00:00Z @4e63d78ae1485f1959d8c404381222a9cf9880ce31a663278cd5b0e340c4ed4b.0
(router-wrap mw r) is r with every route's handler h replaced by (mw h): middleware for one router, applied before mount. The router's own 404 and 405 answers come from no route, so mw does not see them; wrap (router-handler r) instead to cover every request.
