(namespace json.internal)
(def quote-model : (-> String (! [exn] String))
  (fn (s)
    (string-append "\""
      (string-append
        (join ""
          (map
            (fn (c)
              (match (esc (char->int c))
                ((Some t) t)
                ((None) (char->string c))))
            (chars s)))
        "\""))))
