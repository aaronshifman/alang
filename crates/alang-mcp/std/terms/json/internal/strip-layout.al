(namespace json.internal)
(def strip-layout : (-> String (! [exn] String))
  (fn (t)
    (match (fold
             (fn (st c)
               (match st
                 ((Pair mode out)
                   (if (eq mode 2)
                     (Pair 1 (Cons c out))
                     (if (eq mode 1)
                       (Pair (if (eq c #\\) 2 (if (eq c #\") 0 1)) (Cons c out))
                       (if (if (eq c #\space) true (eq c #\newline))
                         st
                         (Pair (if (eq c #\") 1 0) (Cons c out))))))))
             (Pair 0 (Nil))
             (chars t))
      ((Pair _ out) (from-chars (reverse out))))))
