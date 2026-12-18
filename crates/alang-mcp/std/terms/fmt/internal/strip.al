(namespace fmt.internal)
(def strip : (-> (List Int) (! [] (List Int)))
  (fn (ds) (match ds ((Nil) ds) ((Cons d r) (if (eq d 0) (strip r) ds)))))
