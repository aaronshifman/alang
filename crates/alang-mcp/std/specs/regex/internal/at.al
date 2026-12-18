(namespace regex.internal)
(spec at : (-> String Int Int (! [exn] Int))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (eq (at "aé" 3 0) 97)
          (Cons (eq (at "aé" 3 1) 233)
            (Cons (eq (at "aé" 3 3) -1)
              (Cons (eq (at "aé" 3 4) -1)
                (Cons (eq (at "ab" 1 1) -1) (Nil)))))))))
  (prop reads
    (fn (a x)
      (let ((v (gen-scalar x)) (s (string-append a (text-of v))))
        (eq (at s (string-length s) (string-length a)) v)))))
