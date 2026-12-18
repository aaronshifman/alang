(namespace regex)
(def regex-match : (-> Regex String (! [exn] Bool))
  (fn (re s) (is-some (find-at re s 0 false))))
