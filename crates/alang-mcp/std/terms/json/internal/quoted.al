(namespace json.internal)
(def quoted : (-> String String String (List String) (! [exn] (List String)))
  (fn (open s close acc)
    (quote-go s (string->bytes s) (string-length s) close 0 0 (Cons open acc))))
