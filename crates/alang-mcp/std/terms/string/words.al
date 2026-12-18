(namespace string)
(def words : (-> String (! [exn] (List String)))
  (fn (s)
    (let ((flush
            (fn (cur done)
              (match cur
                ((Nil) done)
                ((Cons _ _) (Cons (from-chars (reverse cur)) done))))))
      (match (fold
               (fn (st c)
                 (match st
                   ((Pair done cur)
                     (if (is-space c)
                       (Pair (flush cur done) (Nil))
                       (Pair done (Cons c cur))))))
               (Pair (Nil) (Nil))
               (chars s))
        ((Pair done cur) (reverse (flush cur done)))))))
