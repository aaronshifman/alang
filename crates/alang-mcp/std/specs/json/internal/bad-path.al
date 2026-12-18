(namespace json.internal)
(spec bad-path : (-> Json (! [exn] (Option (List String))))
  (prop example
    (fn ()
      (eq
        (bad-path
          (JObj
            (Cons (Pair "a" (JArr (Cons (JFloat 1.0) (Nil))))
              (Cons
                (Pair "b"
                  (JArr
                    (Cons (JNull)
                      (Cons (JObj (Cons (Pair "c" (JFloat #inf)) (Nil)))
                        (Nil)))))
                (Cons (Pair "d" (JFloat #nan)) (Nil))))))
        (Some (Cons ".b" (Cons "[1]" (Cons ".c" (Nil))))))))
  (prop keys
    (fn ()
      (eq
        (bad-path
          (JObj
            (Cons
              (Pair "a.b"
                (JObj
                  (Cons
                    (Pair ""
                      (JArr
                        (Cons (JObj (Cons (Pair "q\"\n" (JFloat #inf)) (Nil)))
                          (Nil))))
                    (Nil))))
              (Nil))))
        (Some
          (Cons "[\"a.b\"]"
            (Cons "[\"\"]" (Cons "[0]" (Cons "[\"q\\\"\\n\"]" (Nil)))))))))
  (prop leaf
    (fn (x) (eq (bad-path (JFloat x)) (if (is-finite x) (None) (Some (Nil))))))
  (prop object
    (fn (k a l b)
      (eq (bad-path (JObj (Cons (Pair k a) (Cons (Pair l b) (Nil)))))
        (match (bad-path a)
          ((Some p) (Some (Cons (key-seg k) p)))
          ((None) (option-map (fn (p) (Cons (key-seg l) p)) (bad-path b)))))))
  (prop scalars
    (fn (b k s)
      (all (fn (j) (eq (bad-path j) (None)))
        (Cons (JNull)
          (Cons (JBool b)
            (Cons (JInt k)
              (Cons (JStr s)
                (Cons (JArr (Nil)) (Cons (JObj (Nil)) (Nil)))))))))))
