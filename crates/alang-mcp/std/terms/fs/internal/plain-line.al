(namespace fs.internal)
(def plain-line
  (fn (x) (if (contains "\n" x) false (if (ends-with "\r" x) false true))))
