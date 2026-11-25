## #1 2026-11-25T00:00:00Z @6ba2f138a5b671a9eab783666eec6b8d128ff9b016feea742e0b75f9a30e629b.0
io-shell: read-file with the error turned into a message for people: (Err "P: not found") and so on, made by io-error-message with the path as given; content that is not UTF-8 gives (Err "P: invalid utf-8"). Use read-file to match on the IoError instead.
