## #1 2026-11-25T00:00:00Z @83afbe2327d07e4bb0f821b536e1618645830d17fd8c420169c3e86bd338314c.0
(io-error-message p e) is p, ": ", then "not found", "permission denied", "already exists", "is a directory", or MSG for (Other MSG). It is what read-file-string puts in its Err; use it to report any IoError of a file builtin with the path that caused it.
