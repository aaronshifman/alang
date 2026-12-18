(namespace json.internal)
(def str-go : (-> String
                Bytes
                Int
                Int
                (List String)
                (! [exn div] (Result (Pair String Int) JsonError)))
  (fn (s b start i pieces)
    (let ((c (bytes-get i b)))
      (if (> c 92)
        (str-go s b start (+ i 1) pieces)
        (if (> c 34)
          (if (eq c 92)
            (let ((done
                    (if (eq start i)
                      pieces
                      (Cons (substring start i s) pieces))))
              (let ((k (+ i 2)))
                (match (bytes-get (+ i 1) b)
                  (110 (str-go s b k k (Cons "\n" done)))
                  (34 (str-go s b (+ i 1) k done))
                  (92 (str-go s b (+ i 1) k done))
                  (116 (str-go s b k k (Cons "\t" done)))
                  (117
                    (match (escape b (+ i 1))
                      ((Err e) (Err e))
                      ((Ok (Pair t j)) (str-go s b j j (Cons t done)))))
                  (47 (str-go s b (+ i 1) k done))
                  (114 (str-go s b k k (Cons "\r" done)))
                  (98 (str-go s b k k (Cons (char->string (int->char 8)) done)))
                  (102
                    (str-go s b k k (Cons (char->string (int->char 12)) done)))
                  (_ (fail i "bad escape")))))
            (str-go s b start (+ i 1) pieces))
          (if (eq c 34)
            (Ok
              (Pair (join "" (reverse (Cons (substring start i s) pieces)))
                (+ i 1)))
            (if (< c 32)
              (fail i
                (if (end? b i)
                  "unterminated string"
                  "control character in string"))
              (str-go s b start (+ i 1) pieces))))))))
