(namespace string)
(def contains : (-> String String (! [exn] Bool))
  (fn (needle s) (match (string-find needle s) ((Some _) true) ((None) false))))
