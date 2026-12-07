(namespace fmt)
(def fmt-percent : (-> Int Float (! [exn] String)) (fn (digits x) (if (is-finite x) (match (decimal x) ((Pair neg (Pair ds e)) (let ((f (places digits))) (string-append (fixed-text neg f (scale (+ (+ e 2) f) ds)) "%")))) (show x))))
