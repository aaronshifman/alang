(namespace fmt.internal)
(def ds : (-> String (! [exn] (List Int)))
  (fn (s) (map (fn (c) (- (char->int c) 48)) (chars s))))
