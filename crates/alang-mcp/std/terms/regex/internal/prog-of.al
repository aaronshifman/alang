(namespace regex.internal)
(def prog-of : (-> String (! [exn] (Tree Inst)))
  (fn (src) (match (re src) ((RegexOf _ _ _ prog _ _) prog))))
