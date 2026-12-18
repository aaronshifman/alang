(namespace regex.internal)
(def loops? : (-> Ast (! [] Bool))
  (fn (a)
    (match a
      ((ACat xs) (loops-in? xs))
      ((AAlt xs) (loops-in? xs))
      ((ARep _ hi _ x) (if (< hi 0) true (loops? x)))
      ((AGroup _ x) (loops? x))
      (_ false))))
