## #1 2026-11-25T00:00:00Z @05757e2233d1f1df02e0102e60fe56d722672215673011988c38e1744707dd57.0
(route-options pattern h) is (route "OPTIONS" pattern h). A request for "OPTIONS *" has path "*", which no pattern matches (patterns start with /), so it is 404 unless the router-handler is wrapped to answer it.
