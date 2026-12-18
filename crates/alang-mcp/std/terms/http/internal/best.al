(namespace http.internal)
(def best : (-> String
              (List
                (Pair String
                  (Pair Int (Pair (List Int) (List (Pair String String))))))
              (! [exn] (Option Choice)))
  (fn (m hits)
    (option-map (fn (h) (match h ((Pair _ (Pair i (Pair _ ps))) (Chose i ps))))
      (fold
        (fn (acc h)
          (match h
            ((Pair hm (Pair _ (Pair k _)))
              (if (if (eq hm m) true (eq hm "*"))
                (match acc
                  ((None) (Some h))
                  ((Some (Pair _ (Pair _ (Pair bk _))))
                    (if (> (compare k bk) 0) (Some h) acc)))
                acc))))
        (None)
        hits))))
