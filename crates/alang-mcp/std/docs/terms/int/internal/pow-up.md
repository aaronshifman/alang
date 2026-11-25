## #1 2026-11-25T00:00:00Z @6c11bd78b0a67aef3ad492a92129db18ab24fd2ec4b58de81c53d51a1ebf3e24.0
total: p doubles on every recursive call, and only while p <= n - p (so 2p <= n, never overflowing); n is at most 2^62 - 1, so there are at most 62 calls.
