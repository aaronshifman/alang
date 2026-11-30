(namespace json.internal)
(def esc : (-> Int (! [exn] (Option String))) (fn (c) (if (eq c 92) (Some "\\\\") (if (eq c 34) (Some "\\\"") (if (>= c 32) (None) (if (eq c 10) (Some "\\n") (if (eq c 13) (Some "\\r") (if (eq c 9) (Some "\\t") (if (eq c 8) (Some "\\b") (if (eq c 12) (Some "\\f") (Some (string-append (if (< c 16) "\\u000" "\\u001") (substring (% c 16) (+ (% c 16) 1) hex)))))))))))))
