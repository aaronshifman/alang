## #1 2026-11-25T00:00:00Z @d7deec12c15c06df982eba3467c0181c531cb2b7dcc933fd152585c20bf2f460.0
`(regex-match re s)`: whether re matches anywhere in s (Rust's is_match, Go's MatchString): (regex-match re "abc") is true for re = "b". Anchor with ^…$ for a whole-string match: "^b" does not match "abc". Same cost as regex-find.
