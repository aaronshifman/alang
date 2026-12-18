(namespace net.internal)
(def sym
  (fn (n)
    (let ((k (below n 4)))
      (if (eq k 0) #x"0a" (if (eq k 1) #x"0d" (if (eq k 2) #x"61" #x"ff"))))))
