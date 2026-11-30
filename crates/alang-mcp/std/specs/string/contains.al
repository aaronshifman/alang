(namespace string)
(spec contains : (-> String String (! [exn] Bool)) (prop examples (fn () (if (contains "ll" "héllo") (if (contains "" "abc") (not (contains "abd" "abc")) false) false))) (prop inside (fn (a n b) (contains n (string-append a (string-append n b))))) (prop is-find (fn (s n) (eq (contains n s) (match (string-find n s) ((Some _) true) ((None) false))))))
