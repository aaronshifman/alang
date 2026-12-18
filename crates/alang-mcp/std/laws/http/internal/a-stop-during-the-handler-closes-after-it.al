(namespace http.internal)
(law a-stop-during-the-handler-closes-after-it
  (fn ()
    (let ((stopped (ref false)) (out (ref #x"")) (lines (ref (Nil))))
      (let ((io
              (match (mem-io 0
                       4611686018427387903
                       false
                       false
                       false
                       (Cons (Got (two-requests "a" "b")) (Nil))
                       out
                       lines)
                ((Io r w m l g)
                  (Io r
                    w
                    (fn (idle) (if (ref-get stopped) true (m idle)))
                    l
                    g))))
            (app (fn (req) (let ((u (ref-set! true stopped))) (echo req)))))
        (let ((u (serve-conn server-defaults io app #x"")))
          (eq (ref-get out) (expect-text 200 "/a" true)))))))
