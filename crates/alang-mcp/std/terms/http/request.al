(namespace http)
(def request (fn (cl req) (follow cl req 0)))
