(namespace fmt)
(spec fmt-pad-right : (-> Int String (! [exn] String)) (prop examples (fn () (if (eq (fmt-pad-right 4 "ab") "ab  ") (if (eq (fmt-pad-right 3 "é") "é  ") (eq (fmt-pad-right 1 "abc") "abc") false) false))) (prop is-pad-right (fn (w s) (let ((k (% w 40))) (eq (fmt-pad-right k s) (pad-right k #\space s))))))
