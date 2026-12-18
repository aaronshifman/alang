(namespace regex.internal)
(spec expand : (-> (List Piece) Match (! [exn] String))
  (prop examples
    (fn ()
      (match (regex-find (re "(?<k>a)(b)?") "xa")
        ((Some m)
          (list.all (fn (b) b)
            (Cons
              (eq
                (expand
                  (Cons (PText "<") (Cons (PGroup 1) (Cons (PText ">") (Nil))))
                  m)
                "<a>")
              (Cons
                (eq
                  (expand
                    (Cons (PGroup 0)
                      (Cons (PName "k")
                        (Cons (PGroup 2)
                          (Cons (PGroup 3) (Cons (PName "j") (Nil))))))
                    m)
                  "aa")
                (Cons
                  (eq
                    (expand
                      (Cons (PGroup -1)
                        (Cons (PName "99999999999999999999") (Nil)))
                      m)
                    "")
                  (Cons (eq (expand (Nil) m) "") (Nil)))))))
        ((None) false)))))
