(namespace http.internal)
(def headers-kept (fn (hs hs2) (eq (without framing-names hs2) hs)))
