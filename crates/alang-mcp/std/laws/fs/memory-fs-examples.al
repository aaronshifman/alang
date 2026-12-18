(namespace fs)
(law memory-fs-examples
  (fn ()
    (if (eq (with-memory-fs (fn () (Pair (fs-list "/") (fs-list "."))))
          (Pair (Ok (Nil)) (Ok (Nil))))
      (with-memory-fs
        (fn ()
          (let ((w1 (fs-write "x" "d/a"))
                (w2 (fs-write "n" "./d//n"))
                (w3 (fs-write "" "d/s/t"))
                (w4 (fs-write "hello" "e"))
                (w5 (fs-write-bytes #x"0102" "/r/b"))
                (w6 (fs-write "" "../up"))
                (w7 (fs-write "" "dz")))
            (all (fn (b) b)
              (Cons (eq (fs-read "./d//a") (Ok "x"))
                (Cons (eq (fs-read "d/n") (Ok "n"))
                  (Cons (eq (fs-read "../up") (Ok ""))
                    (Cons (eq (fs-read "./d") (Err (IsDirectory)))
                      (Cons (eq (fs-read "nope") (Err (NotFound)))
                        (Cons (eq (fs-write "y" "./d") (Err (IsDirectory)))
                          (Cons
                            (eq (fs-write "y" "./d/a/z")
                              (Err (Other "not a directory")))
                            (Cons
                              (eq (fs-list ".")
                                (Ok (Cons "d" (Cons "dz" (Cons "e" (Nil))))))
                              (Cons (eq (fs-list "/") (Ok (Cons "r" (Nil))))
                                (Cons (eq (fs-list "/r") (Ok (Cons "b" (Nil))))
                                  (Cons
                                    (eq (fs-list "./d/")
                                      (Ok
                                        (Cons "a" (Cons "n" (Cons "s" (Nil))))))
                                    (Cons
                                      (eq (fs-list "./d/a")
                                        (Err (Other "not a directory")))
                                      (Cons (eq (fs-list "zz") (Err (NotFound)))
                                        (Cons
                                          (eq (fs-info "./e")
                                            (Ok (FileInfo 5 false 0)))
                                          (Cons
                                            (eq (fs-info "/r/b")
                                              (Ok (FileInfo 2 false 0)))
                                            (Cons
                                              (eq (fs-info "./d")
                                                (Ok (FileInfo 0 true 0)))
                                              (Cons
                                                (eq (fs-info "zz")
                                                  (Err (NotFound)))
                                                (Nil))))))))))))))))))))))
      false)))
