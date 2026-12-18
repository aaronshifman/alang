(namespace http)
(def client-new : (-> Unit (! [async] Client))
  (fn (u) (client-with (None) 5 16777216 4)))
