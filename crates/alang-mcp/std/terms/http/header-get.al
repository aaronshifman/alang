(namespace http)
(def header-get : (-> (List (Pair String String)) String (! [exn] (Option String))) (fn (hs name) (let ((n (lower name))) (option-map (fn (p) (match p ((Pair _ v) v))) (find (fn (p) (match p ((Pair k _) (eq (lower k) n)))) hs)))))
