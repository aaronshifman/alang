(namespace regex.internal)
(spec scalars-from : (-> String Int Int (! [exn div] (List (Pair Int Int))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (scalars-from "aé€😀" 10 0)
            (Cons (Pair 0 97)
              (Cons (Pair 1 233)
                (Cons (Pair 3 8364) (Cons (Pair 6 128512) (Nil))))))
          (Cons
            (eq (scalars-from "abc" 2 0)
              (Cons (Pair 0 97) (Cons (Pair 1 98) (Nil))))
            (Cons (eq (scalars-from "abc" 3 3) (Nil))
              (Cons (eq (scalars-from "abc" 3 4) (Nil))
                (Cons (eq (scalars-from "" 0 0) (Nil)) (Nil)))))))))
  (prop reads
    (fn (a x b)
      (let ((s (string-append a (string-append (text-of (gen-scalar x)) b))))
        (eq
          (map (fn (p) (match p ((Pair i c) (char->int (string-char-at i s)))))
            (scalars-from s (string-length s) 0))
          (map char->int (chars s))))))
  (prop resumes
    (fn (a x b)
      (let ((t (string-append (text-of (gen-scalar x)) b))
            (s (string-append a t))
            (k (string-length a)))
        (eq (scalars-from s (string-length s) k)
          (map (fn (p) (match p ((Pair i c) (Pair (+ i k) c))))
            (scalars-from t (string-length t) 0)))))))
