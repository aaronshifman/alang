## #1 2026-11-25T00:00:00Z @66ffdcf87223288cecac61f42e61cf08d67ce3c0749dc65c90d9e8ac3e0a85aa.0
Calls f in ascending key order: (map-fold f init m) is (f (... (f init k1 v1) ...) kn vn). map-to-list, map-keys and map-values are ascending too (each a direct in-order walk, without map-fold's closure).
