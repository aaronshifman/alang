(namespace int)
(def gcd (fn (a b) (if (eq b 0) (abs a) (gcd b (% a b)))))
