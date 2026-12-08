## #1 2026-11-25T00:00:00Z @17f13b541e4343a52bef6c09768e2866ab9d09d7de7d59d6a0944024262f3d7d.0
`(hm-update f k m)`: f gets k's current value ((Some v) or (None)); (Some w) binds k to w, (None) unbinds k. f is called exactly once, before m changes, and may itself use m.
