## #1 2026-11-25T00:00:00Z @448e25a54f6d477d4a1f9c00140fe7ed55f5287673063213239fb6080adc06a4.0
total: Euclid's algorithm. When b is not 0, |a % b| < |b| (% truncates toward zero), so the magnitude of the second argument falls on every call until it is 0.

## #2 2026-11-25T00:00:00Z @448e25a54f6d477d4a1f9c00140fe7ed55f5287673063213239fb6080adc06a4.0
Always non-negative, except that (gcd INT_MIN 0), (gcd 0 INT_MIN) and (gcd INT_MIN INT_MIN) are INT_MIN (2^62 does not fit, and abs wraps). (gcd 0 0) is 0. Its row has exn only because it uses %; it never divides by 0.
