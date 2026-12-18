(namespace regex.internal)
(def err : (forall (a) (-> Int String (! [] (Result a RegexError))))
  (fn (at why) (Err (RegexError at why))))
