(namespace fmt)
(def fmt-hex : (-> Int (! [exn] String)) (fn (n) (signed 4 16 n)))
