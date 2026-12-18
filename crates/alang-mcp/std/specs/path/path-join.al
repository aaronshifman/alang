(namespace path)
(spec path-join : (-> String String (! [exn] String))
  (prop absolute
    (fn (a b) (eq (path-join a (string-append "/" b)) (string-append "/" b))))
  (prop empty-left (fn (b) (eq (path-join "" b) b)))
  (prop empty-right (fn (a) (eq (path-join a "") a)))
  (prop ends
    (fn (abs ns n)
      (let ((b (name n))) (ends-with b (path-join (path abs ns) b)))))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair (Pair a b) r) (eq (path-join a b) r))))
        (Cons (Pair (Pair "a" "b") "a/b")
          (Cons (Pair (Pair "a/" "b") "a/b")
            (Cons (Pair (Pair "/" "b") "/b")
              (Cons (Pair (Pair "a" "/b") "/b")
                (Cons (Pair (Pair "" "b") "b")
                  (Cons (Pair (Pair "a" "") "a")
                    (Cons (Pair (Pair "" "") "")
                      (Cons (Pair (Pair "a//" "b") "a//b") (Nil))))))))))))
  (prop inserts
    (fn (m n)
      (let ((a (name m)) (b (name n)))
        (if (eq a "")
          true
          (if (eq b "")
            true
            (eq (path-join a b) (string-append a (string-append "/" b))))))))
  (prop slash
    (fn (a n)
      (let ((b (name n)))
        (if (eq b "")
          true
          (eq (path-join (string-append a "/") b)
            (string-append a (string-append "/" b))))))))
