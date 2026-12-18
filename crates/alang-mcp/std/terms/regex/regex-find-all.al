(namespace regex)
(def regex-find-all : (-> Regex String (! [exn] (List Match)))
  (fn (re s)
    (internal.all re
      s
      (string->bytes s)
      (string-length s)
      0
      false
      false
      (Nil))))
