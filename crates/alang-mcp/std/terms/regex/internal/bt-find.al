(namespace regex.internal)
(def bt-find : (-> String
                 Ast
                 Int
                 Int
                 Int
                 (! [exn div] (Pair Int (Option (List Int)))))
  (fn (s ast g fuel i)
    (let ((n (string-length s)))
      (if (> i n)
        (Pair fuel (None))
        (match (bt s
                 n
                 (AGroup 0 ast)
                 fuel
                 i
                 (map (fn (_) -1) (range 0 (* 2 (+ g 1))))
                 (fn (f j cs) (Pair f (Some cs))))
          ((Pair f (None)) (bt-find s ast g f (after s n i)))
          (found found))))))
