## #1 2026-11-25T00:00:00Z @0b4839df1a250cc3112c6bb8ed248d03cdb69c6f875b560a8b5569d5f09191db.0
ASCII only: a-z become A-Z; every other character, including non-ASCII letters like é, is returned unchanged. Its row has exn only because it uses int->char; it never fails.
