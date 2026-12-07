(namespace fmt.internal)
(def fixed-text : (-> Bool Int (List Int) (! [exn] String)) (fn (neg f n) (let ((ds (pad-digits (+ f 1) n))) (let ((k (- (length ds) f))) (string-append (if neg "-" "") (string-append (text (take k ds)) (if (eq f 0) "" (string-append "." (text (drop k ds))))))))))
