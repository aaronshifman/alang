(namespace http.internal)
(def abort-line : (-> String String String String (! [exn] String))
  (fn (method path code message)
    (join ""
      (Cons "abort "
        (Cons method
          (Cons " "
            (Cons (escape-controls path)
              (Cons ": "
                (Cons code
                  (Cons ": " (Cons (escape-controls message) (Nil))))))))))))
