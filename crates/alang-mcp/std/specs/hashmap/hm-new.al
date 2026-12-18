(namespace hashmap)
(spec hm-new : (forall (k v) (-> Unit (! [st exn] (HashMap k v))))
  (prop empty
    (fn ()
      (let ((m (the (HashMap Int Int) (hm-new))))
        (if (eq (hm-size m) 0) (eq (hm-to-list m) (Nil)) false))))
  (prop fresh
    (fn (k v)
      (let ((a (the (HashMap Int Int) (hm-new)))
            (b (the (HashMap Int Int) (hm-new))))
        (let ((done (hm-put k v a))) (eq (hm-size b) 0))))))
