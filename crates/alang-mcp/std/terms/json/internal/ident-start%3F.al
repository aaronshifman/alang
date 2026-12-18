(namespace json.internal)
(def ident-start? : (-> Char (! [] Bool))
  (fn (c)
    (let ((n (char->int c)))
      (if (if (<= 97 n) (<= n 122) false)
        true
        (if (if (<= 65 n) (<= n 90) false)
          true
          (if (eq n 95) true (eq n 36)))))))
