(namespace http.internal)
(def respond-test
  (fn (head app)
    (http-test (make-request (if head "HEAD" "GET") "/" (Nil) #x"") app)))
