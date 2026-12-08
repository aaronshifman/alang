(namespace regex.internal)
(def re : (-> String (! [exn] Regex)) (fn (src) (match (regex-compile src) ((Ok re) re) ((Err (RegexError i why)) (panic (string-append why (string-append " at " (show i))))))))
