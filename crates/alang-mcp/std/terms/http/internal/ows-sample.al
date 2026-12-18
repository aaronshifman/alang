(namespace http.internal)
(def ows-sample
  (fn (ns)
    (fold
      (fn (b n)
        (bytes-append b
          (let ((k (below n 3)))
            (if (eq k 0) #x"20" (if (eq k 1) #x"09" #x"61")))))
      #x""
      ns)))
