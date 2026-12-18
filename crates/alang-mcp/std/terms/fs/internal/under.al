(namespace fs.internal)
(def under
  (fn (dir)
    (if (eq dir "") "" (if (ends-with "/" dir) dir (string-append dir "/")))))
