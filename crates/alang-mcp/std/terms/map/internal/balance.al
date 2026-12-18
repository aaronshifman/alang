(namespace map.internal)
(def balance
  (fn (k v l r)
    (let ((sl (map-size l)) (sr (map-size r)))
      (if (heavy sr sl)
        (rotate-l k v l r)
        (if (heavy sl sr)
          (rotate-r k v l r)
          (MapNode (+ 1 (+ sl sr)) k v l r))))))
