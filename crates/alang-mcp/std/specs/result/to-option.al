(namespace result)
(spec to-option : (forall (a x) (-> (Result a x) (! [] (Option a))))
  (prop err (fn (x) (eq (to-option (the (Result Int Int) (Err x))) (None))))
  (prop ok (fn (v) (eq (to-option (the (Result Int Int) (Ok v))) (Some v)))))
