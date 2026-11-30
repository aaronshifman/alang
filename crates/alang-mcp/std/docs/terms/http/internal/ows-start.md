## #1 2026-11-25T00:00:00Z @a36d97cb7d872106359e118f47fc4b84da5a1c579aca7ce5d6de0687a2b93fa6.0
total: each call returns, or recurses with i + 1; it returns i once i >= e, so it makes at most e - i + 1 calls. The div comes only from recursing on an Int, which the checker cannot see is bounded.
