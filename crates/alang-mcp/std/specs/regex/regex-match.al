(namespace regex)
(spec regex-match : (-> Regex String (! [exn] Bool))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (regex-match (re "b") "abc")
          (Cons (not (regex-match (re "^b") "abc"))
            (Cons (regex-match (re "\\ba") "a") (Nil)))))))
  (prop is-find
    (fn (s)
      (let ((re (re "a(b|é)*")))
        (eq (regex-match re s) (is-some (regex-find re s)))))))
