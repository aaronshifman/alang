(namespace regex.internal)
(def st-of : (-> String (! [exn] St))
  (fn (src) (St (scalars src) 0 (Nil) false)))
