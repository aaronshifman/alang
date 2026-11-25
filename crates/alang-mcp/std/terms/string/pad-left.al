(namespace string)
(def pad-left (fn (s width c) (string-append (from-chars (map (fn (_) c) (range (length (chars s)) width))) s)))
