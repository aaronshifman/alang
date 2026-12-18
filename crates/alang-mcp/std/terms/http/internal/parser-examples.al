(namespace http.internal)
(def parser-examples
  (fn (pr)
    (all (fn (x) x)
      (append (parser-status pr false)
        (append (parser-framing pr false)
          (append (parser-chunked pr false)
            (append (parser-limits pr false) (parser-waits pr false))))))))
