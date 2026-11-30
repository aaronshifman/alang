## #1 2026-11-25T00:00:00Z @5f7db1d39a45537a86dc3829fad97bc3d1c53935c861759daecde0b19d381109.0
total: the stream's states are s + k*gamma for k < 2^63, all distinct (gamma is odd), and mix is a bijection, so within 2^63 draws every 63-bit value is drawn once; at least half of all draws are accepted for every n random-int passes (limit + 1 >= 2^61), so some draw is accepted.
