(namespace float)
(def float-parse : (-> String (! [exn] (Option Float))) (fn (s) (let ((t (trim s))) (if (eq t "#nan") (Some #nan) (if (eq t "#inf") (Some #inf) (if (eq t "#-inf") (Some #-inf) (match (chars t) ((Cons #\+ (Cons d r)) (if (is-digit d) (string->float (from-chars (Cons d r))) (None))) (_ (string->float t)))))))))
