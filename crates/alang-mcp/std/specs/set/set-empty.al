(namespace set)
(spec set-empty : (forall (a) (Set a))
  (prop empty (fn () (agrees (the (Set Int) set-empty) (Nil))))
  (prop no-element (fn (x) (not (set-has x (the (Set Int) set-empty))))))
