(namespace fmt.internal)
(def escape : (-> String (! [exn] String))
  (fn (s) (replace "}" "}}" (replace "{" "{{" s))))
