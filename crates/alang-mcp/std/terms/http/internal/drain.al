(namespace http.internal)
(def drain : (-> Stream Int Int (! [io exn async div] Unit))
  (fn (s until left)
    (let ((ms (- until (now-ms unit))))
      (if (if (<= left 0) true (<= ms 0))
        unit
        (match (timeout ms (fn () (stream-read 65536 s)))
          ((Some (Ok b))
            (if (eq (bytes-length b) 0)
              unit
              (drain s until (- left (bytes-length b)))))
          (_ unit))))))
