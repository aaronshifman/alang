## #1 2026-11-25T00:00:00Z @6c11bd78b0a67aef3ad492a92129db18ab24fd2ec4b58de81c53d51a1ebf3e24.0
total: for p >= 1, the only case that occurs (its only caller, pow, passes p = 1 and n >= 0). p doubles on every recursive call, and only while p <= n - p; for n >= 0 that means 2p <= n, so p never overflows, and n is at most 2^62 - 1, so there are at most 62 calls. With p <= 0 it would loop forever.
