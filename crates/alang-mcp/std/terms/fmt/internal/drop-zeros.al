(namespace fmt.internal)
(def drop-zeros : (-> (List Int) (! [] (List Int)))
  (fn (ds)
    (match ds
      ((Nil) (Cons 0 (Nil)))
      ((Cons d r) (if (eq d 0) (drop-zeros r) ds)))))
