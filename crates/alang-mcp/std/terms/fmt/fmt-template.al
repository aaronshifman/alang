(namespace fmt)
(def fmt-template : (-> String (List String) (! [exn] (Result String FmtError)))
  (fn (tmpl args)
    (internal.scan tmpl
      (string->bytes tmpl)
      (string-length tmpl)
      0
      0
      args
      (Nil))))
