(namespace string)
(def pad-left (fn (width c s) (string-append (from-chars (map (fn (_) c) (range (length (chars s)) width))) s)))
