(namespace regex.internal)
(spec parse-alt : (-> St (! [exn div] (Result (Pair Ast St) RegexError)))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (parse-alt (st-of "a|b)c"))
            (Ok
              (Pair (AAlt (Cons (lit false 97) (Cons (lit false 98) (Nil))))
                (St (tail-of "a|b)c" 3) 0 (Nil) false))))
          (Cons
            (eq (parse-alt (st-of "ab"))
              (Ok
                (Pair (ACat (Cons (lit false 97) (Cons (lit false 98) (Nil))))
                  (St (Nil) 0 (Nil) false))))
            (Cons
              (eq (parse-alt (st-of "|(?i)a"))
                (Ok
                  (Pair (AAlt (Cons (AEmpty) (Cons (lit true 97) (Nil))))
                    (St (Nil) 0 (Nil) true))))
              (Cons
                (eq (parse-alt (st-of "a|*"))
                  (Err
                    (RegexError 2 "missing argument to repetition operator")))
                (Cons
                  (eq (parse-alt (st-of "+"))
                    (Err
                      (RegexError 0 "missing argument to repetition operator")))
                  (Nil))))))))))
