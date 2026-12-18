(namespace regex.internal)
(def width : (-> Int (! [] Int))
  (fn (c) (if (< c 128) 1 (if (< c 2048) 2 (if (< c 65536) 3 4)))))
