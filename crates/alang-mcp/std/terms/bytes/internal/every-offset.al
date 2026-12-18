(namespace bytes.internal)
(def every-offset : (-> Unit (! [] (List Bytes)))
  (fn ()
    (Cons table
      (Cons (bytes-append #x"00" table)
        (Cons (bytes-append #x"0000" table) (Nil))))))
