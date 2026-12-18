(namespace path)
(spec path-ext : (-> String (! [exn] (Option String)))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair s r) (eq (path-ext s) r))))
        (Cons (Pair "a.txt" (Some "txt"))
          (Cons (Pair "a.tar.gz" (Some "gz"))
            (Cons (Pair "dir.d/a" (None))
              (Cons (Pair ".bashrc" (None))
                (Cons (Pair "a." (None))
                  (Cons (Pair "..x" (Some "x"))
                    (Cons (Pair "/x/b.c/" (Some "c"))
                      (Cons (Pair "." (None))
                        (Cons (Pair ".." (None))
                          (Cons (Pair "" (None)) (Nil))))))))))))))
  (prop ext
    (fn (abs ns m y)
      (let ((n (name m)) (x (plain y)))
        (if (eq n "")
          true
          (if (eq x "")
            true
            (eq
              (path-ext
                (path-join (path abs ns)
                  (string-append n (string-append "." x))))
              (Some x)))))))
  (prop hidden
    (fn (m) (eq (path-ext (string-append "d.e/." (plain m))) (None))))
  (prop no-dot
    (fn (m)
      (let ((n (plain m)))
        (if (eq n "") true (eq (path-ext (string-append "d.e/" n)) (None))))))
  (prop suffix
    (fn (abs ns)
      (let ((p (path abs ns)))
        (match (path-ext p)
          ((Some e) (ends-with (string-append "." e) (path-name p)))
          ((None) true)))))
  (prop trailing-dot
    (fn (m) (eq (path-ext (string-append (name m) ".")) (None)))))
