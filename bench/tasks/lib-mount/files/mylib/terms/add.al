(def add : (-> Cents Cents Cents) (fn (a b) (match (Pair a b) ((Pair (Cents x) (Cents y)) (Cents (+ x y))))))
