(namespace regex.internal)
(def step : (-> (Tree Inst)
              Int
              Int
              Int
              Bool
              Int
              (List (Pair Int (List Int)))
              Run
              (Option (List Int))
              (! [exn] (Pair Run (Option (List Int)))))
  (fn (prog n j c cw c2 ts next matched)
    (match ts
      ((Nil) (Pair next matched))
      ((Cons (Pair pc caps) r)
        (match (get pc prog)
          ((IClass neg rs)
            (if (if (>= c 0) (in-class? neg rs c) false)
              (step prog
                n
                j
                c
                cw
                c2
                r
                (add prog j n cw c2 next (+ pc 1) caps)
                matched)
              (step prog n j c cw c2 r next matched)))
          (_ (Pair next (Some caps))))))))
