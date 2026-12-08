(namespace hashmap.internal)
(def reserved : (-> (HashTable Int Int) Int Int Int Int (! [st exn] Bool)) (fn (t live gone bits want) (match t ((TableOf l2 g2 b2 a2) (if (eq l2 live) (if (< want 0) (if (eq g2 gone) (if (eq b2 bits) (eq (array-length a2) (shift-left bits 1)) false) false) (if (eq g2 0) (if (eq b2 want) (eq (array-length a2) (shift-left want 1)) false) false)) false)))))
