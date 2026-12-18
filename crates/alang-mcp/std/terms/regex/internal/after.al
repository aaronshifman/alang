(namespace regex.internal)
(def after : (-> String Int Int (! [exn] Int))
  (fn (s n i) (+ i (width (at s n i)))))
