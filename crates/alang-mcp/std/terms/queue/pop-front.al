(namespace queue)
(def pop-front : (forall (a) (-> (Queue a) (! [] (Option (Pair a (Queue a))))))
  (fn (q)
    (match q
      ((QueueOf lf f lr r)
        (match f
          ((Cons x f2) (Some (Pair x (check (- lf 1) f2 lr r))))
          ((Nil)
            (match r
              ((Nil) (None))
              ((Cons x _) (Some (Pair x queue-empty))))))))))
