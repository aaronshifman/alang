(namespace regex.internal)
(def emit-cat : (-> Int (List Ast) (List Inst) (! [div] (List Inst)))
  (fn (pc xs acc)
    (match xs
      ((Nil) acc)
      ((Cons x r) (emit-cat (+ pc (size x)) r (emit pc x acc))))))
