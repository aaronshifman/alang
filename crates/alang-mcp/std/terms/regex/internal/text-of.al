(namespace regex.internal)
(def text-of : (-> Int (! [exn] String)) (fn (c) (char->string (int->char c))))
