(namespace int)
(def gcd : (-> Int Int (! [exn div] Int))
  (fn (a b) (if (eq b 0) (abs a) (gcd b (% a b)))))
