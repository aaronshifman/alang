(namespace http.internal)
(def route-as
  (fn (rt m any)
    (let ((r (routes (Cons rt (Nil))))
          (got (Chose 0 (Cons (Pair "x" "v") (Nil)))))
      (all (fn (x) x)
        (Cons (eq (select m "/p/v" r) got)
          (Cons
            (eq
              (resp-status
                ((router-handler r) (make-request m "/p/v" (Nil) #x"")))
              299)
            (Cons
              (eq (select "NOPE" "/p/v" r)
                (if any got (Wrong (allow (Cons m (Nil))))))
              (Cons (eq (select m "/q/v" r) (NoRoute)) (Nil)))))))))
