(namespace http)
(def request (fn (req cl) (follow cl req 0)))
