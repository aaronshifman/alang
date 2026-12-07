(namespace fmt)
(spec fmt-pad-left : (-> Int String (! [exn] String)) (prop examples (fn () (if (eq (fmt-pad-left 4 "ab") "  ab") (if (eq (fmt-pad-left 3 "é") "  é") (eq (fmt-pad-left 1 "abc") "abc") false) false))) (prop is-pad-left (fn (w s) (let ((k (% w 40))) (eq (fmt-pad-left k s) (pad-left k #\space s))))))
