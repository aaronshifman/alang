(namespace fs.internal)
(def below (fn (d k) (if (eq d ".") (if (starts-with "/" k) (None) (if (eq (first-seg k) "..") (None) (Some k))) (let ((u (under d))) (if (starts-with u k) (if (eq k u) (None) (Some (substring (string-length u) (string-length k) k))) (None))))))
