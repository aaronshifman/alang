## #1 2026-11-25T00:00:00Z @45877ae58e3b46a20769362ab14d987b2301f8e06190d2df98512941e22b52e5.0
io-shell: read-file with the error turned into a message for people: (Err "P: not found") and so on, made by io-error-message with the path as given; content that is not UTF-8 gives (Err "P: invalid utf-8"). Use read-file to match on the IoError instead.
