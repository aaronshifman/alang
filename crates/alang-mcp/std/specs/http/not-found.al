(namespace http)
(spec not-found : (forall (e) (ServerResponse e))
  (prop examples
    (fn ()
      (resp-is not-found
        404
        (text-type "text/plain")
        (string->bytes "Not Found")))))
