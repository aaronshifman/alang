(namespace fmt.internal)
(def at? : (-> Int Int Bytes Int (! [exn] Bool))
  (fn (i c b n) (if (< i n) (eq (bytes-get i b) c) false)))
