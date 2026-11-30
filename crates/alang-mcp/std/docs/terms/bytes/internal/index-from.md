## #1 2026-11-25T00:00:00Z @47520b514a9cad93bd33795f6b72d6be4ead57144b5f1487727b9fee39570f77.0
total: each call returns, or recurses with i + 1; it returns None once i + (bytes-length needle) > (bytes-length b), so it makes at most (bytes-length b) - (bytes-length needle) - i + 2 calls (one when i is already past the end).
