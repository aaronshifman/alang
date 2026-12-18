(namespace fmt.internal)
(def scan : (-> String
              Bytes
              Int
              Int
              Int
              (List String)
              (List String)
              (! [exn div] (Result String FmtError)))
  (fn (t b n i start args acc)
    (if (>= i n)
      (match args
        ((Nil) (Ok (join "" (reverse (Cons (substring start n t) acc)))))
        ((Cons _ _) (Err (FmtError n "more arguments than holes"))))
      (let ((c (bytes-get i b)))
        (if (eq c 123)
          (if (at? (+ i 1) 123 b n)
            (scan t
              b
              n
              (+ i 2)
              (+ i 2)
              args
              (Cons "{" (Cons (substring start i t) acc)))
            (if (at? (+ i 1) 125 b n)
              (match args
                ((Cons a r)
                  (scan t
                    b
                    n
                    (+ i 2)
                    (+ i 2)
                    r
                    (Cons a (Cons (substring start i t) acc))))
                ((Nil) (Err (FmtError i "more holes than arguments"))))
              (Err (FmtError i "a { starts a hole {} or an escape {{"))))
          (if (eq c 125)
            (if (at? (+ i 1) 125 b n)
              (scan t
                b
                n
                (+ i 2)
                (+ i 2)
                args
                (Cons "}" (Cons (substring start i t) acc)))
              (Err (FmtError i "a } must be doubled: }}")))
            (scan t b n (+ i 1) start args acc)))))))
