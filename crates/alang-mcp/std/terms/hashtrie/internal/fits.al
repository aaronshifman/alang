(namespace hashtrie.internal)
(def fits : (-> Int (List Int) (! [] Bool))
  (fn (h path)
    (all (fn (b) b) (zip-with (fn (m c) (eq (bit-and h m) c)) masks path))))
