(namespace http.internal)
(law url-examples
  (fn ()
    (all (fn (x) x)
      (Cons (url-parse-examples url-parse)
        (Cons (url-show-examples url-show)
          (Cons (url-resolve-examples url-resolve) (Nil)))))))
