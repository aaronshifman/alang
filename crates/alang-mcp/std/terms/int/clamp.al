(namespace int)
(def clamp : (-> Int Int Int (! [] Int)) (fn (lo hi x) (max lo (min x hi))))
