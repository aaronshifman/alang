(namespace string)
(def replace : (-> String String String (! [exn] String))
  (fn (old new s) (join new (split old s))))
