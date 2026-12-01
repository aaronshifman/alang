(namespace http.internal)
(def under-root? : (-> String String (! [exn] Bool)) (fn (root target) (if (eq root target) true (starts-with (if (ends-with "/" root) root (string-append root "/")) target))))
