(namespace float)
(def lerp : (-> Float Float Float (! [] Float))
  (fn (a b t)
    (if (if (<=. t 0.0) (<=. 0.0 t) false)
      a
      (if (eq t 1.0)
        b
        (if (if (<=. a b) (<=. b a) false)
          a
          (let ((d (-. b a)))
            (if (is-finite d)
              (+. a (*. t d))
              (+. (*. (-. 1.0 t) a) (*. t b)))))))))
