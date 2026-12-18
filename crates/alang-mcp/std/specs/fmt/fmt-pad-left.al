(namespace fmt)
(spec fmt-pad-left : (-> Int String (! [exn] String))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (fmt-pad-left 4 "ab") "  ab")
          (Cons (eq (fmt-pad-left 3 "é") "  é")
            (Cons (eq (fmt-pad-left 1 "abc") "abc") (Nil)))))))
  (prop is-pad-left
    (fn (w s)
      (let ((k (% w 40))) (eq (fmt-pad-left k s) (pad-left k #\space s))))))
