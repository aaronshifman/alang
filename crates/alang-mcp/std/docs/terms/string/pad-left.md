## #1 2026-11-25T00:00:00Z @763cebc7a77e84c60abd712fe323424f56bf46aff07b71e9b46683b246c8175a.0
Width is counted in chars, not bytes: (pad-left "é" 3 #\0) is "00é". A string already at least width chars long is returned unchanged.
