(namespace http.internal)
(def clean-value? : (-> String (! [exn] Bool))
  (fn (v) (all value-char? (chars v))))
