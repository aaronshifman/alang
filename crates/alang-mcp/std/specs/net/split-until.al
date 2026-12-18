(namespace net)
(spec split-until : (-> Bytes Bytes (! [exn] (Option (Pair Bytes Bytes))))
  (prop empty-delim (fn (b) (eq (split-until #x"" b) (None))))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair (Pair b d) r) (eq (split-until d b) r))))
        (Cons (Pair (Pair #x"" #x"0d0a") (None))
          (Cons (Pair (Pair #x"61" #x"") (None))
            (Cons
              (Pair (Pair #x"610d0a62" #x"0d0a") (Some (Pair #x"61" #x"62")))
              (Cons (Pair (Pair #x"0d0a" #x"0d0a") (Some (Pair #x"" #x"")))
                (Cons
                  (Pair (Pair #x"616161" #x"6161") (Some (Pair #x"" #x"61")))
                  (Cons (Pair (Pair #x"610d" #x"0d0a") (None))
                    (Cons
                      (Pair (Pair #x"0d0d0a0d0a" #x"0d0a")
                        (Some (Pair #x"0d" #x"0d0a")))
                      (Nil)))))))))))
  (prop model
    (fn (ns ms)
      (let ((b (sample ns)) (d (sample ms)))
        (eq (split-until d b)
          (if (eq (bytes-length d) 0)
            (None)
            (match (find-model b d 0)
              ((None) (None))
              ((Some i)
                (Some
                  (Pair (bytes-slice 0 i b)
                    (bytes-slice (+ i (bytes-length d))
                      (bytes-length b)
                      b))))))))))
  (prop planted
    (fn (ns m ms)
      (let ((d (bytes-append (sym m) #x"0a"))
            (a (sample-no-nl ns))
            (c (sample ms)))
        (eq (split-until d (bytes-append a (bytes-append d c)))
          (Some (Pair a c))))))
  (prop rejoins
    (fn (b d)
      (match (split-until d b)
        ((Some (Pair x y)) (eq (bytes-append x (bytes-append d y)) b))
        ((None) true)))))
