(namespace regex.internal)
(def search : (-> (Tree Inst)
                (Tree Int)
                (List Int)
                String
                Int
                Bool
                Int
                Bool
                Int
                Bool
                Run
                (Option (List Int))
                (! [exn div] (Option (List Int))))
  (fn (prog none init s n anch i pw c more run matched)
    (match run
      ((Run ts _)
        (if (if (eq ts (Nil)) (not more) false)
          matched
          (let ((j (+ i (width c))) (cw (word? c)))
            (let ((c2 (at s n j))
                  (run1 (if more (add prog i n pw c run 0 init) run)))
              (match run1
                ((Run rts _)
                  (match (step prog
                           n
                           j
                           c
                           cw
                           c2
                           (reverse rts)
                           (Run (Nil) none)
                           matched)
                    ((Pair next m2)
                      (if (< c 0)
                        m2
                        (search prog
                          none
                          init
                          s
                          n
                          anch
                          j
                          cw
                          c2
                          (if anch false (is-none m2))
                          next
                          m2)))))))))))))
