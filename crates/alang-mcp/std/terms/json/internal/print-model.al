(namespace json.internal)
(def print-model : (-> Json (! [exn] String)) (fn (j) (match j ((JNull) "null") ((JBool b) (if b "true" "false")) ((JInt k) (show k)) ((JFloat x) (show x)) ((JStr s) (quote-model s)) ((JArr xs) (string-append "[" (string-append (print-model-arr xs) "]"))) ((JObj kvs) (string-append "{" (string-append (print-model-obj kvs) "}"))))))
