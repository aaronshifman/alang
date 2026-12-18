(namespace http.internal)
(def log-line : (-> String String Int Int (! [] String))
  (fn (method path status ms)
    (string-append
      (join " "
        (Cons method
          (Cons path (Cons (from-int status) (Cons (from-int ms) (Nil))))))
      "ms")))
