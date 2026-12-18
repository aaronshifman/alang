(namespace float.internal)
(def to-unit : (-> Float (! [] Float))
  (fn (t) (let ((a (float-abs t))) (/. a (+. 1.0 a)))))
