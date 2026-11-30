## #1 2026-11-25T00:00:00Z @d19cc3f4b4169ed7b2fd470d226b22454638b7f79002db96eba109f72f125b0a.0
Width is counted in chars, not bytes: (pad-left 3 #\0 "é") is "00é". A string already at least width chars long is returned unchanged.
