(namespace fmt.internal)
(def gen-digits : (-> (List Int) (! [exn] (List Int)))
  (fn (xs) (map (fn (d) (abs (% d 10))) (take 15 xs))))
