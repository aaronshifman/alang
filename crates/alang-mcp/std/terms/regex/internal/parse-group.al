(namespace regex.internal)
(def parse-group : (-> Int
                     (List (Pair Int Int))
                     Int
                     (List (Pair String Int))
                     Bool
                     (! [exn div] (Result (Pair Ast St) RegexError)))
  (fn (at r g names ci)
    (if (next-is? 63 r)
      (let ((r2 (drop 1 r)))
        (if (next-is? 58 r2)
          (close-group at (parse-alt (St (drop 1 r2) g names ci)) ci (fn (b) b))
          (if (next-is? 60 r2)
            (match (name-go at (drop 1 r2) (Nil))
              ((Err e) (Err e))
              ((Ok (Pair name r3))
                (if (any (fn (p) (match p ((Pair m _) (eq m name)))) names)
                  (err at (string-append "duplicate group name " name))
                  (let ((k (+ g 1)))
                    (close-group at
                      (parse-alt (St r3 k (Cons (Pair name k) names) ci))
                      ci
                      (fn (b) (AGroup k b)))))))
            (if (eq (map (fn (p) (match p ((Pair _ c) c))) r2) (Cons 105 (Nil)))
              (err at "missing )")
              (err at
                "unsupported group: (?:…), (?<name>…) and (?i) are supported")))))
      (let ((k (+ g 1)))
        (close-group at
          (parse-alt (St r k names ci))
          ci
          (fn (b) (AGroup k b)))))))
