## #1 2026-11-25T00:00:00Z @886e277366b1f45a487cf3dbea35b966c06caf28602999b4db93bc9f6fc73906.0
`(regex-match re s)`: whether re matches anywhere in s (Rust's is_match, Go's MatchString): (regex-match re "abc") is true for re = "b". Anchor with ^…$ for a whole-string match: "^b" does not match "abc". Same cost as regex-find.
