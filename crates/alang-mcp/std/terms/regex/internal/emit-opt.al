(namespace regex.internal)
(def emit-opt : (-> Int Int Bool Ast Int (List Inst) (! [div] (List Inst)))
  (fn (pc k greedy x end acc)
    (if (<= k 0)
      acc
      (emit-opt (+ pc (+ 1 (size x)))
        (- k 1)
        greedy
        x
        end
        (emit (+ pc 1) x (Cons (split greedy (+ pc 1) end) acc))))))
