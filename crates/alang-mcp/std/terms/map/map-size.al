(namespace map)
(def map-size (fn (m) (match m ((MapLeaf) 0) ((MapNode s _ _ _ _) s))))
