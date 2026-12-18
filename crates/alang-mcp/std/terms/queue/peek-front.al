(namespace queue)
(def peek-front : (forall (a) (-> (Queue a) (! [] (Option a))))
  (fn (q)
    (match q
      ((QueueOf _ f _ r)
        (match f
          ((Cons x _) (Some x))
          ((Nil) (match r ((Cons x _) (Some x)) ((Nil) (None)))))))))
