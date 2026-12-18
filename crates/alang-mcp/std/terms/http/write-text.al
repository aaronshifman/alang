(namespace http)
(def write-text : (-> String (! [Respond] Unit))
  (fn (s) (write (string->bytes s))))
