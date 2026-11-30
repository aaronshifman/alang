(namespace json.internal)
(def hex4 : (-> Bytes Int (! [exn] (Option Int))) (fn (b i) (let ((h1 (hexval (bytes-get i b)))) (if (< h1 0) (None) (let ((h2 (hexval (bytes-get (+ i 1) b)))) (if (< h2 0) (None) (let ((h3 (hexval (bytes-get (+ i 2) b)))) (if (< h3 0) (None) (let ((h4 (hexval (bytes-get (+ i 3) b)))) (if (< h4 0) (None) (Some (+ (* 4096 h1) (+ (* 256 h2) (+ (* 16 h3) h4))))))))))))))
