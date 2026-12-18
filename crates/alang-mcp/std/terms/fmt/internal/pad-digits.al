(namespace fmt.internal)
(def pad-digits : (-> Int (List Int) (! [] (List Int)))
  (fn (w ds) (append (map (fn (_) 0) (range (length ds) w)) ds)))
