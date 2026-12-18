(namespace string)
(def trim : (-> String (! [exn] String))
  (fn (s)
    (let ((strip
            (fn (cs)
              (fold
                (fn (acc c)
                  (match acc
                    ((Nil) (if (is-space c) acc (Cons c acc)))
                    ((Cons _ _) (Cons c acc))))
                (Nil)
                cs))))
      (from-chars (strip (strip (chars s)))))))
