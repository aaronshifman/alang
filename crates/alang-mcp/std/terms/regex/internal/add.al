(namespace regex.internal)
(def add : (-> (Tree Inst)
             Int
             Int
             Bool
             Int
             Run
             Int
             (List Int)
             (! [exn div] Run))
  (fn (prog i n pw next run pc caps)
    (match run
      ((Run ts seen)
        (match (visit pc seen)
          ((None) run)
          ((Some seen2)
            (let ((run2 (Run ts seen2)))
              (match (get pc prog)
                ((IJmp x) (add prog i n pw next run2 x caps))
                ((ISplit x y)
                  (add prog
                    i
                    n
                    pw
                    next
                    (add prog i n pw next run2 x caps)
                    y
                    caps))
                ((ISave k)
                  (add prog i n pw next run2 (+ pc 1) (set-slot k i caps)))
                ((IAssert k)
                  (if (holds k i n pw next)
                    (add prog i n pw next run2 (+ pc 1) caps)
                    run2))
                (_ (Run (Cons (Pair pc caps) ts) seen2))))))))))
