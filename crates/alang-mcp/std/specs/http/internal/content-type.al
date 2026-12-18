(namespace http.internal)
(spec content-type : (-> String (! [exn] String))
  (prop examples (fn () (content-type-examples content-type))))
