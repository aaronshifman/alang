(namespace http.internal)
(spec fault-line : (-> String String String String (! [] String)) (prop examples (fn () (all (fn (x) x) (Cons (eq (fault-line "GET" "/a" "eval.panic" "boom") "500 GET /a: eval.panic: boom") (Cons (eq (fault-line "POST" "*" "eval.div_by_zero" "") "500 POST *: eval.div_by_zero: ") (Nil)))))))
