(namespace fmt.internal)
(def magnitude-text : (-> String (! [exn] String))
  (fn (s) (if (starts-with "-" s) (substring 1 (string-length s) s) s)))
