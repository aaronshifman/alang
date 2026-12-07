(namespace fmt)
(def fmt-float-fixed : (-> Int Float (! [exn] String)) (fn (digits x) (if (is-finite x) (match (decimal x) ((Pair neg (Pair ds e)) (let ((f (places digits))) (fixed-text neg f (scale (+ e f) ds))))) (show x))))
