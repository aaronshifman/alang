## #1 2026-11-25T00:00:00Z @46973c85942deffee59a2a1cab0bdc5e0c7b57b0d880539a947ff7b8f1915074.0
`(json-get key j)`: the value of the last pair with that key in an object, or (None) when there is none or j is not an object. O(n) in the object's pairs; for many lookups, convert once with json-to-map.
