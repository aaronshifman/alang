## #1 2026-11-25T00:00:00Z @4bf3020b5941350ab20dc72442927519d29a2dd881a4a780a1430b44202cb80e.0
Width is counted in chars, not bytes: (pad-left "é" 3 #\0) is "00é". A string already at least width chars long is returned unchanged.
