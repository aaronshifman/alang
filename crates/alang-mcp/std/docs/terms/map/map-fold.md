## #1 2026-11-25T00:00:00Z @06544e1c24415ebf598aa32ff7463da76442aeeef1ec21274c6671ac1007c503.0
Calls f in ascending key order: (map-fold f init m) is (f (... (f init k1 v1) ...) kn vn). map-to-list, map-keys and map-values are ascending too (each a direct in-order walk, without map-fold's closure).
