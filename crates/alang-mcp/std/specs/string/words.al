(namespace string)
(spec words : (-> String (! [exn] (List String)))
  (prop example
    (fn () (eq (words "  a\tb\n\nc ") (Cons "a" (Cons "b" (Cons "c" (Nil)))))))
  (prop model
    (fn (s)
      (eq (words s)
        (filter (fn (w) (not (eq w ""))) (split " " (spaces-to-space s))))))
  (prop rejoin
    (fn (xs)
      (let ((ws
              (filter (fn (w) (not (eq w "")))
                (map (fn (x) (without #\space x)) xs))))
        (eq (words (spaced ws)) ws)))))
