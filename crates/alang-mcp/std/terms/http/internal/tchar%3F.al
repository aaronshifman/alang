(namespace http.internal)
(def tchar? (fn (c) (if (is-alpha c) true (if (is-digit c) true (is-some (string-find "!#$%&'*+-.^_`|~" (char->string c)))))))
