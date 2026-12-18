(namespace regex.internal)
(def bt-rep : (-> String
                Int
                Int
                Int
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
  (fn (s n lo hi greedy x f i caps k)
    (if (> lo (if (< hi 0) 1 0))
      (bt s
        n
        x
        f
        i
        caps
        (fn (f2 j cs)
          (bt-rep s n (- lo 1) (if (< hi 0) hi (- hi 1)) greedy x f2 j cs k)))
      (if (eq hi 0)
        (k f i caps)
        (let ((more
                (fn (f1)
                  (if (< hi 0)
                    (bt-loop s n true greedy x f1 i caps k)
                    (bt s
                      n
                      x
                      f1
                      i
                      caps
                      (fn (f2 j cs)
                        (bt-rep s n 0 (- hi 1) greedy x f2 j cs k))))))
              (stop (fn (f1) (k f1 i caps))))
          (if (eq lo 1)
            (more f)
            (match (if greedy (more f) (stop f))
              ((Pair f2 (None)) (if greedy (stop f2) (more f2)))
              (found found))))))))
