(namespace regex.internal)
(def states : (-> Ast (! [] (Result Int RegexError)))
  (fn (ast)
    (let ((size (+ 3 (size ast))))
      (if (> size max-states)
        (Err
          (RegexError 0
            (string-append "pattern too large: "
              (string-append (show size)
                (string-append " states (the limit is "
                  (string-append (show max-states) ")"))))))
        (Ok size)))))
