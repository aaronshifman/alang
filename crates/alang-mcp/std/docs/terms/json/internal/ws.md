## #1 2026-11-25T00:00:00Z @f6ee7cac37556d25eb4d2d99655f8eb15dcdc1aab200a5c59ad898632a464f19.0
total: each call returns, or recurses at i + 1 after a whitespace byte at i; the sentinel 0 byte that ends b is not whitespace, so there are at most (bytes-length b) - i calls.
