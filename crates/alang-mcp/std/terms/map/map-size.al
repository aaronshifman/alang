(namespace map)
(def map-size : (forall (k v) (-> (Map k v) (! [] Int)))
  (fn (m) (match m ((MapLeaf) 0) ((MapNode s _ _ _ _) s))))
