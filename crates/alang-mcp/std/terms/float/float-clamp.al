(namespace float)
(def float-clamp : (-> Float Float Float (! [] Float))
  (fn (lo hi x) (float-max lo (float-min x hi))))
