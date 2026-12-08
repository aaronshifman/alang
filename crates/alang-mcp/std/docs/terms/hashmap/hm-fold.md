## #1 2026-11-25T00:00:00Z @a74e3cec8098750b94245f9e7af2896ab1d40c5d62aa0f5cd45802b6070a404c.0
`(hm-fold f acc m)`: folds f over the bindings, `(f acc k v)` for each, in table order (unspecified). It folds a snapshot taken at the call (hm-to-list's bindings), so f may change m and still sees every binding m had, once.
