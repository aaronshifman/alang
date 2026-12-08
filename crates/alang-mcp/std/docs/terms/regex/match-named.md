## #1 2026-11-25T00:00:00Z @519b62e9b0120b6c66e4f735d09768f199ac27b6e7ac3ae9d37bd974c05a5e35.0
`(match-named name m)`: the text the group (?<name>…) captured: for "(?<k>\\w+)=(?<v>\\w*)" in "x a=1", (match-named "k" m) is (Some "a"). (None) when no group has that name or it did not take part.
