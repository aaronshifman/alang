(namespace hashmap.internal)
(def home : (-> Int Int (! [exn] Int))
  (fn (bits h) (shift-right-logical (- 63 bits) h)))
