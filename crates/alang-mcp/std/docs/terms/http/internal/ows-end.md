## #1 2026-11-25T00:00:00Z @47af2da16927eab89aeea81e044e9e60512fba08083c0be86dbed60431ed9517.0
total: each call returns, or recurses with e - 1; it returns e once e <= i, so it makes at most e - i + 1 calls. The div comes only from recursing on an Int, which the checker cannot see is bounded.
