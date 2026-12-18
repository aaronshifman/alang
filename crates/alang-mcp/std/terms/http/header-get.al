(namespace http)
(def header-get : (-> String
                    (List (Pair String String))
                    (! [exn] (Option String)))
  (fn (name hs)
    (let ((n (lower name)))
      (option-map (fn (p) (match p ((Pair _ v) v)))
        (find (fn (p) (match p ((Pair k _) (eq (lower k) n)))) hs)))))
