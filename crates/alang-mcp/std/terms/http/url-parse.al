(namespace http)
(def url-parse (fn (s) (parse-absolute (before s "#"))))
