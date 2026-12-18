(namespace hashtrie.internal)
(def chunk : (-> Int (List Int) (! [] Int))
  (fn (h ms) (match ms ((Nil) h) ((Cons mk _) (bit-and h mk)))))
