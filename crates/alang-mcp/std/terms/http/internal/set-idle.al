(namespace http.internal)
(def set-idle : (-> Int Stream Bool ConnState (! [] ConnState))
  (fn (id s idle cs)
    (match cs
      ((ConnState stop n xs t)
        (let ((others
                (filter (fn (p) (match p ((Pair j _) (not (eq j id))))) xs)))
          (ConnState stop
            n
            (if (if idle (not stop) false) (Cons (Pair id s) others) others)
            t))))))
