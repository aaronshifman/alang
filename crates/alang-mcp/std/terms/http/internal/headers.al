(namespace http.internal)
(def headers : (-> (List Bytes) (! [exn] (Option (List (Pair String String)))))
  (fn (ls)
    (option-map reverse
      (fold
        (fn (acc l)
          (match acc
            ((Some hs)
              (if (folded? l)
                (match hs
                  ((Cons (Pair k v) r)
                    (option-map
                      (fn (x)
                        (Cons
                          (Pair k
                            (trim-ows (string-append v (string-append " " x))))
                          r))
                      (value-text l)))
                  ((Nil) (None)))
                (option-map (fn (h) (Cons h hs)) (header l))))
            ((None) acc)))
        (Some (Nil))
        ls))))
