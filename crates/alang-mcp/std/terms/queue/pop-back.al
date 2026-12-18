(namespace queue)
(def pop-back : (forall (a) (-> (Queue a) (! [] (Option (Pair a (Queue a))))))
  (fn (q)
    (match q
      ((QueueOf lf f lr r)
        (match r
          ((Cons x r2) (Some (Pair x (check lf f (- lr 1) r2))))
          ((Nil)
            (match f
              ((Nil) (None))
              ((Cons x _) (Some (Pair x queue-empty))))))))))
