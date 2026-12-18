(namespace map)
(data (Map k v) (opaque) (generate-via map-from-list) (canonical-via map-to-list)
  (MapLeaf)
  (MapNode Int k v (Map k v) (Map k v)))
