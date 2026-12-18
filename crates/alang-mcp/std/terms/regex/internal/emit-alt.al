(namespace regex.internal)
(def emit-alt : (-> Int (List Ast) (List Inst) (! [div] (List Inst)))
  (fn (pc xs acc)
    (match xs
      ((Nil) acc)
      ((Cons x r)
        (match r
          ((Nil) (emit pc x acc))
          ((Cons _ _)
            (let ((sx (size x)) (end (+ pc (size (AAlt xs)))))
              (emit-alt (+ pc (+ 2 sx))
                r
                (Cons (IJmp end)
                  (emit (+ pc 1)
                    x
                    (Cons (ISplit (+ pc 1) (+ pc (+ 2 sx))) acc)))))))))))
