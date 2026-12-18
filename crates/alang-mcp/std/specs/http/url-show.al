(namespace http)
(spec url-show : (-> Url (! [exn] String))
  (prop examples (fn () (url-show-examples url-show))))
