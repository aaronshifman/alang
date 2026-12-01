## #1 2026-11-25T00:00:00Z @425425b7716651f11d568da92cbc306b2f487b3da49e6c055f94c543eabd9689.0
(route-options pattern h) is (route "OPTIONS" pattern h). A request for "OPTIONS *" has path "*", which no pattern matches (patterns start with /), so it is 404 unless the router-handler is wrapped to answer it.
