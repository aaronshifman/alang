## #1 2026-11-25T00:00:00Z @5198a50a08973d551431a904c2edc898927a68aa537ccfd679a1e70c51d5a500.0
Groups adjacent runs of elements whose keys are equal under `eq`, keeping the input order; each run is paired with its first element's key. (group-by key (sort-by key xs)) groups all equal keys (when compare and eq agree on the keys). The key is called once per element, left to right.
