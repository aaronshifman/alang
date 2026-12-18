(namespace json.internal)
(def finite? : (-> Json (! [exn] Bool))
  (fn (j) (match (bad-path j) ((None) true) ((Some _) false))))
