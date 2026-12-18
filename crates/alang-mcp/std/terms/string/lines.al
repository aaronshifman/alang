(namespace string)
(def lines : (-> String (! [exn] (List String)))
  (fn (s) (lines-go s 0 0 false (chars s))))
