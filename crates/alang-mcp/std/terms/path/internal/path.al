(namespace path.internal)
(def path
  (fn (abs ns)
    (let ((segs (map seg ns)))
      (if abs
        (string-append "/" (join "/" segs))
        (join "/" (drop-empty segs))))))
