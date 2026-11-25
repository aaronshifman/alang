## #1 2026-11-25T00:00:00Z @6fd6f790d39ff4f1d4ea137402629d6fb3f67f6b9fb3c07dcebc076608dc9544.0
Calls f in ascending key order: (map-fold f init m) is (f (... (f init k1 v1) ...) kn vn). map-to-list, map-keys and map-values are folds, so they are ascending too.
