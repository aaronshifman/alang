(namespace regex)
(spec regex-match : (-> Regex String (! [exn] Bool)) (prop examples (fn () (if (regex-match (re "b") "abc") (not (regex-match (re "^b") "abc")) false))) (prop is-find (fn (s) (let ((re (re "a(b|é)*"))) (eq (regex-match re s) (is-some (regex-find re s)))))))
