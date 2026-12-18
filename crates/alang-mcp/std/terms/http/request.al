(namespace http)
(def request : (-> Request
                 Client
                 (! [io exn div async] (Result Response HttpError)))
  (fn (req cl) (follow cl req 0)))
