(namespace json.internal)
(def finite? : (-> Json (! [] Bool)) (fn (j) (match (bad-path j) ((None) true) ((Some _) false))))
