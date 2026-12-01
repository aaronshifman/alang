(namespace http.internal)
(def rel-under : (-> String String (! [exn] (Option String))) (fn (root target) (if (eq root target) (Some "") (let ((pre (if (ends-with "/" root) root (string-append root "/")))) (if (starts-with pre target) (Some (substring (string-length pre) (string-length target) target)) (None))))))
