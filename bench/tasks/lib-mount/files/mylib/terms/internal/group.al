(namespace internal)
(def group : (-> String String) (fn (digits) (let ((n (string-length digits))) (if (<= n 3) digits (string-append (group (substring 0 (- n 3) digits)) (string-append "," (substring (- n 3) n digits)))))))
