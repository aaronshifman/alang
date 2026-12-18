(namespace http.internal)
(def sample-no-nl
  (fn (ns)
    (fold
      (fn (b n)
        (bytes-append b
          (let ((k (below n 3)))
            (if (eq k 0) #x"0d" (if (eq k 1) #x"3a" #x"61")))))
      #x""
      ns)))
