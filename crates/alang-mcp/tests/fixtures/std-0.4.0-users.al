(def size (fn (m) (match m ((lib.std.map.MapLeaf) 0) ((lib.std.map.MapNode s _ _ _ _) s))))
(def blank (lib.std.map.MapLeaf))
(def count (fn (m) (lib.std.map.map-size m)))
