## #1 2026-11-25T00:00:00Z @a9504ebf725fd4cdefae95007c6081b310ce5204e03519b195483c6a16c345bb.0
(io-error-message p e) is p, ": ", then "not found", "permission denied", "already exists", "is a directory", or MSG for (Other MSG). It is what read-file-string puts in its Err; use it to report any IoError of a file builtin with the path that caused it.
