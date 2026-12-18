(namespace http)
(spec ok : (forall (e) (-> String (! [] (ServerResponse e))))
  (prop text-200
    (fn (s) (resp-is (ok s) 200 (text-type "text/plain") (string->bytes s)))))
