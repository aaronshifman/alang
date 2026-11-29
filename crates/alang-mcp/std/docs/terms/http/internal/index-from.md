## #1 2026-11-25T00:00:00Z @48d1e64537c82fc18811ff0fb3cbe55b5fc252cdd799698341979aacb96ee924.0
total: each call returns, or recurses with i + 1; it returns None once i >= (bytes-length b), so it makes at most (bytes-length b) - i + 1 calls. The div comes only from recursing on an Int, which the checker cannot see is bounded.
