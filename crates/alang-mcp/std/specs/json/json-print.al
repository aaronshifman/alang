(namespace json)
(spec json-print : (-> Json (! [exn] (Result String JsonError)))
  (prop control-chars
    (fn ()
      (eq
        (json-print
          (JStr
            (from-chars
              (map int->char
                (Cons 0
                  (Cons 8 (Cons 9 (Cons 12 (Cons 31 (Cons 127 (Nil)))))))))))
        (Ok
          (string-append "\"\\u0000\\b\\t\\f\\u001f"
            (string-append (char->string (int->char 127)) "\""))))))
  (prop edge-floats
    (fn ()
      (eq
        (map (fn (x) (ok-text (json-print (JFloat x))))
          (Cons -0.0
            (Cons 5.0e-324
              (Cons 1.7976931348623157e308
                (Cons 1.0e300 (Cons 1.0e16 (Nil)))))))
        (Cons "-0.0"
          (Cons "5.0e-324"
            (Cons "1.7976931348623157e308"
              (Cons "1.0e300" (Cons "1.0e16" (Nil)))))))))
  (prop error-path
    (fn (j)
      (eq (match (json-print j) ((Ok _) (None)) ((Err e) (Some e)))
        (option-map print-error (bad-path j)))))
  (prop examples
    (fn ()
      (eq
        (json-print
          (JObj
            (Cons
              (Pair "a\n"
                (JArr
                  (Cons (JInt -1)
                    (Cons (JFloat 2.5)
                      (Cons (JStr "é\"\\")
                        (Cons (JBool false)
                          (Cons (JBool true) (Cons (JNull) (Nil)))))))))
              (Cons (Pair "b" (JObj (Nil)))
                (Cons (Pair "" (JArr (Nil))) (Nil))))))
        (Ok
          "{\"a\\n\":[-1,2.5,\"é\\\"\\\\\",false,true,null],\"b\":{},\"\":[]}"))))
  (prop finite-prints
    (fn (j)
      (eq (match (json-print j) ((Ok _) true) ((Err _) false)) (finite? j))))
  (prop floats
    (fn (x)
      (if (is-finite x)
        (let ((t (ok-text (json-print (JFloat x)))))
          (if (eq t (show x))
            (if (if (contains "." t) true (contains "e" t))
              (eq (string->float t) (Some x))
              false)
            false))
        true)))
  (prop is-model
    (fn (j)
      (match (json-print j) ((Ok t) (eq t (print-model j))) ((Err _) true))))
  (prop non-finite
    (fn (k)
      (eq
        (json-print
          (JObj
            (Cons
              (Pair "a"
                (JArr (Cons (JNull) (Cons (JFloat (non-finite k)) (Nil)))))
              (Nil))))
        (Err (JsonError -1 "cannot print NaN or infinity at $.a[1]")))))
  (prop runs
    (fn ()
      (eq (json-print (JStr "ab\"cd\\\\ef\ngh😀ij\t"))
        (Ok "\"ab\\\"cd\\\\\\\\ef\\ngh😀ij\\t\""))))
  (prop strings (fn (s) (eq (json-print (JStr s)) (Ok (quote-model s))))))
