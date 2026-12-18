(namespace regex.internal)
(def bt-loop : (-> String
                 Int
                 Bool
                 Bool
                 Ast
                 Int
                 Int
                 (List Int)
                 (-> Int
                   Int
                   (List Int)
                   (! [exn div] (Pair Int (Option (List Int)))))
                 (! [exn div] (Pair Int (Option (List Int)))))
  (fn (s n first greedy x f i caps k)
    (bt s
      n
      x
      f
      i
      caps
      (fn (f2 j cs)
        (if (eq j i)
          (if first (k f2 j cs) (Pair f2 (None)))
          (let ((again (fn (f3) (bt-loop s n false greedy x f3 j cs k)))
                (stop (fn (f3) (k f3 j cs))))
            (match (if greedy (again f2) (stop f2))
              ((Pair f3 (None)) (if greedy (stop f3) (again f3)))
              (found found))))))))
