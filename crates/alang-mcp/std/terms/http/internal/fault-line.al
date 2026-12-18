(namespace http.internal)
(def fault-line : (-> String String String String (! [exn] String))
  (fn (method path code message)
    (join ""
      (Cons "500 "
        (Cons method
          (Cons " "
            (Cons (escape-controls path)
              (Cons ": "
                (Cons code
                  (Cons ": " (Cons (escape-controls message) (Nil))))))))))))
