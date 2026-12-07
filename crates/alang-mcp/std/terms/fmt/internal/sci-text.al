(namespace fmt.internal)
(def sci-text : (-> Bool Int (List Int) Int (! [exn] String)) (fn (neg f m p) (let ((ds (pad-digits (+ f 1) m))) (string-append (if neg "-" "") (string-append (text (take 1 ds)) (string-append (if (eq f 0) "" (string-append "." (text (drop 1 ds)))) (string-append "e" (show p))))))))
