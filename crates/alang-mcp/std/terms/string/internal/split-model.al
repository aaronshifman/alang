(namespace string.internal)
(def split-model
  (fn (s sep)
    (let ((rsep (reverse (chars sep))))
      (match rsep
        ((Nil) (Cons s (Nil)))
        ((Cons _ _)
          (match (fold
                   (fn (st c)
                     (match st
                       ((Pair fields field)
                         (let ((grown (Cons c field)))
                           (if (eq (take (length rsep) grown) rsep)
                             (Pair
                               (Cons
                                 (from-chars
                                   (reverse (drop (length rsep) grown)))
                                 fields)
                               (Nil))
                             (Pair fields grown))))))
                   (Pair (Nil) (Nil))
                   (chars s))
            ((Pair fields field)
              (reverse (Cons (from-chars (reverse field)) fields)))))))))
