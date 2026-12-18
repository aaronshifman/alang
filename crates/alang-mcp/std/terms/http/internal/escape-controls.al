(namespace http.internal)
(def escape-controls : (-> String (! [exn] String))
  (fn (s)
    (let ((digit
            (fn (d)
              (char->string (int->char (if (< d 10) (+ 48 d) (+ 87 d)))))))
      (join ""
        (map
          (fn (c)
            (if (value-char? c)
              (char->string c)
              (let ((k (char->int c)))
                (string-append "\\x"
                  (string-append (digit (/ k 16)) (digit (% k 16)))))))
          (chars s))))))
