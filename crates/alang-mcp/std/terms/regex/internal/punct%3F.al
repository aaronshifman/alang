(namespace regex.internal)
(def punct? : (-> Int (! [] Bool))
  (fn (c)
    (if (if (>= c 33) (<= c 47) false)
      true
      (if (if (>= c 58) (<= c 64) false)
        true
        (if (if (>= c 91) (<= c 96) false)
          true
          (if (>= c 123) (<= c 126) false))))))
