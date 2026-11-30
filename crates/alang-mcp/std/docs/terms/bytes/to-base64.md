## #1 2026-11-25T00:00:00Z @523f3a221dbac9fd46acc486f1f557a20cbef983958ccf4f29eec394ee1658e4.0
RFC 4648 §4 base64 (standard alphabet A-Z a-z 0-9 + /), padded with = to a multiple of 4 chars: (to-base64 #x"666f") is "Zm8=". To base64 and back with from-base64 costs about 120 eval steps a byte: 64 KiB takes about 7.8M of the default 10M.
