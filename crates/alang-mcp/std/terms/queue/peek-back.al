(namespace queue)
(def peek-back : (forall (a) (-> (Queue a) (! [] (Option a))))
  (fn (q)
    (match q
      ((QueueOf _ f _ r)
        (match r
          ((Cons x _) (Some x))
          ((Nil) (match f ((Cons x _) (Some x)) ((Nil) (None)))))))))
