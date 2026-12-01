(namespace http.internal)
(def fault-line : (-> String String String String (! [] String)) (fn (method path code message) (join "" (Cons "500 " (Cons method (Cons " " (Cons path (Cons ": " (Cons code (Cons ": " (Cons message (Nil))))))))))))
