## #1 2026-11-25T00:00:00Z @13a80e6df5a362ac6add5416e1cb0274c159dd2fdb970c4bc45afe0fd0dd1535.0
total: a map over (range 0 (array-length a)), so one array-get per index and nothing else. The div comes only from array-get reading a value of a type variable out of the heap (it might be a function that loops when called); array-to-list never calls an element.
