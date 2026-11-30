(namespace float.internal)
(def to-unit : (-> Float (! [] Float)) (fn (t) (let ((a (fabs t))) (/. a (+. 1.0 a)))))
