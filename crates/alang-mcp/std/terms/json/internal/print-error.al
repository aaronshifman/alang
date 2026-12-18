(namespace json.internal)
(def print-error : (-> (List String) (! [] JsonError))
  (fn (segs)
    (JsonError -1
      (string-append "cannot print NaN or infinity at $" (join "" segs)))))
