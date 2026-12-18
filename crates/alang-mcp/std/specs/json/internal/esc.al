(namespace json.internal)
(spec esc : (-> Int (! [exn] (Option String)))
  (prop around
    (fn ()
      (eq
        (map esc
          (Cons 31
            (Cons 32 (Cons 33 (Cons 35 (Cons 91 (Cons 93 (Cons 127 (Nil)))))))))
        (Cons (Some "\\u001f")
          (Cons (None)
            (Cons (None)
              (Cons (None)
                (Cons (None) (Cons (None) (Cons (None) (Nil)))))))))))
  (prop controls
    (fn ()
      (eq
        (join ""
          (map (fn (c) (match (esc c) ((Some t) t) ((None) "?"))) (range 0 32)))
        "\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007\\b\\t\\n\\u000b\\f\\r\\u000e\\u000f\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017\\u0018\\u0019\\u001a\\u001b\\u001c\\u001d\\u001e\\u001f")))
  (prop plain
    (fn (k)
      (let ((c (+ 32 (bit-and k 1048575))))
        (if (eq c 34) true (if (eq c 92) true (eq (esc c) (None)))))))
  (prop quote-and-backslash
    (fn () (if (eq (esc 34) (Some "\\\"")) (eq (esc 92) (Some "\\\\")) false))))
