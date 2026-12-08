(namespace regex.internal)
(def none-of : (-> String (! [exn] Run)) (fn (src) (match (re src) ((RegexOf _ _ _ _ none) (Run (Nil) none)))))
