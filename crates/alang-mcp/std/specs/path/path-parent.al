(namespace path)
(spec path-parent : (-> String (! [exn] (Option String)))
  (prop child
    (fn (l m)
      (let ((a (name l)) (n (name m)))
        (if (eq a "")
          true
          (if (eq n "")
            true
            (eq (path-parent (string-append a (string-append "/" n)))
              (Some a)))))))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair s r) (eq (path-parent s) r))))
        (Cons (Pair "/" (None))
          (Cons (Pair "" (None))
            (Cons (Pair "a" (None))
              (Cons (Pair "a/" (None))
                (Cons (Pair "/a" (Some "/"))
                  (Cons (Pair "a/b" (Some "a"))
                    (Cons (Pair "a/b/" (Some "a"))
                      (Cons (Pair "a//b" (Some "a"))
                        (Cons (Pair "//a" (Some "/"))
                          (Cons (Pair "/x//y/z" (Some "/x//y"))
                            (Nil))))))))))))))
  (prop no-slash
    (fn (m)
      (let ((n (name m)))
        (if (eq (path-parent n) (None))
          (eq (path-parent (string-append n "/")) (None))
          false))))
  (prop prefix
    (fn (abs ns)
      (let ((p (path abs ns)) (q (path-parent p)))
        (if (eq (path-parent (string-append p "/")) q)
          (match q ((Some r) (starts-with r p)) ((None) true))
          false))))
  (prop recombines
    (fn (abs ns)
      (let ((p (path-normalize (path abs ns))))
        (match (path-parent p)
          ((Some q) (eq (path-join q (path-name p)) p))
          ((None) true)))))
  (prop root-child
    (fn (m)
      (let ((n (name m)))
        (if (eq n "")
          true
          (eq (path-parent (string-append "/" n)) (Some "/")))))))
