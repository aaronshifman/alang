(namespace map.internal)
(def shaped (fn (m) (match m ((MapLeaf) true) ((MapNode s _ _ l r) (let ((sl (count l)) (sr (count r))) (if (eq s (+ 1 (+ sl sr))) (if (if (<= (+ sl sr) 1) true (if (<= sl (* 3 sr)) (<= sr (* 3 sl)) false)) (if (shaped l) (shaped r) false) false) false))))))
