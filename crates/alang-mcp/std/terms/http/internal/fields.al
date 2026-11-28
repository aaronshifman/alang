(namespace http.internal)
(def fields (fn (hs n) (concat-map (fn (p) (match p ((Pair k v) (if (eq (lower k) n) (map trim-ows (split v ",")) (Nil))))) hs)))
