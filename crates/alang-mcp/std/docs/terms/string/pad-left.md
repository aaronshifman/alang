## #1 2026-11-25T00:00:00Z @fde004dd3059bd8975f2409808568d54ea9b326e197bc067aff22afdcb4a4ab6.0
Width is counted in chars, not bytes: (pad-left 3 #\0 "é") is "00é". A string already at least width chars long is returned unchanged.
