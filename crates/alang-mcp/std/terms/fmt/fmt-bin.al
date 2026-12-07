(namespace fmt)
(def fmt-bin : (-> Int (! [exn] String)) (fn (n) (signed 1 63 n)))
