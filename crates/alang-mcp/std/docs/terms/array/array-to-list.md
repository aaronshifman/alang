## #1 2026-11-25T00:00:00Z @efb00669a902bb3684d0e4b8b097188e80447c8a5c79c8960d6985b55e87946b.0
total: a map over (range 0 (array-length a)), so one array-get per index and nothing else. The div comes only from array-get reading a value of a type variable out of the heap (it might be a function that loops when called); array-to-list never calls an element.
