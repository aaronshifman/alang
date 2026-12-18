(namespace http.internal)
(def run-io
  (fn (opts gap room trace idle-stop busy-stop reads app)
    (let ((out (ref #x"")) (lines (ref (Nil))))
      (let ((u
              (serve-conn opts
                (mem-io gap room trace idle-stop busy-stop reads out lines)
                app
                #x"")))
        (Pair (ref-get out) (reverse (ref-get lines)))))))
