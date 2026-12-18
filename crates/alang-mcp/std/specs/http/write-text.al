(namespace http)
(spec write-text : (-> String (! [Respond] Unit))
  (prop utf-8
    (fn (s)
      (eq (respond-test false (http-handler (fn (req) (write-text s))))
        (respond-test false
          (respond-plain 200 (Nil) (Cons (string->bytes s) (Nil))))))))
