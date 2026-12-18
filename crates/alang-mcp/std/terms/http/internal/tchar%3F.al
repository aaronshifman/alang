(namespace http.internal)
(def tchar?
  (fn (c)
    (if (is-alpha c)
      true
      (if (is-digit c)
        true
        (is-some (string-find (char->string c) "!#$%&'*+-.^_`|~"))))))
