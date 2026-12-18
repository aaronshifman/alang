(namespace http)
(effect Respond
  (set-status : (-> Int Unit))
  (set-header : (-> String String Unit))
  (write : (-> Bytes Unit))
  (finish : (-> Unit)))
