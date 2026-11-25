## #1 2026-11-25T00:00:00Z @83dff434ca02692fb004680d3e7244d5d13c603e8788b8b92bbf123e7e021816.0
total: a map over (range 0 (array-length a)), so one array-get per index and nothing else. The div comes only from array-get reading a value of a type variable out of the heap (it might be a function that loops when called); array-to-list never calls an element.
