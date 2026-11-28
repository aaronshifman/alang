## #1 2026-11-25T00:00:00Z @480766537e84dc6457f8affe8794f964ba051d41eb29afaa4544b058ce2ae19a.0
total: each call returns, or recurses with i + 1; it returns None once i >= (bytes-length b), so it makes at most (bytes-length b) - i + 1 calls. The div comes only from recursing on an Int, which the checker cannot see is bounded.
