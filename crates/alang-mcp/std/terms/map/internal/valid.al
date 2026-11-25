(namespace map.internal)
(def valid (fn (m) (if (shaped m) (ascending (inorder m (Nil))) false)))
