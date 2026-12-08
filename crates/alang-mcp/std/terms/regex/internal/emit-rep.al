(namespace regex.internal)
(def emit-rep : (-> Int Int Int Bool Ast (List Inst) (! [div] (List Inst))) (fn (pc lo hi greedy x acc) (let ((sx (size x))) (if (> lo 0) (emit-rep (+ pc sx) (- lo 1) (- hi 1) greedy x (emit pc x acc)) (if (< hi 0) (Cons (IJmp pc) (emit (+ pc 1) x (Cons (split greedy (+ pc 1) (+ pc (+ sx 2))) acc))) (emit-opt pc hi greedy x (+ pc (* hi (+ sx 1))) acc))))))
