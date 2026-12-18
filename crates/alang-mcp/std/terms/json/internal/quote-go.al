(namespace json.internal)
(def quote-go : (-> String
                  Bytes
                  Int
                  String
                  Int
                  Int
                  (List String)
                  (! [exn div] (List String)))
  (fn (s b n close start i acc)
    (if (>= i n)
      (Cons (string-append (substring start n s) close) acc)
      (let ((c (bytes-get i b)))
        (if (> c 92)
          (quote-go s b n close start (+ i 1) acc)
          (match (esc c)
            ((Some t)
              (quote-go s
                b
                n
                close
                (+ i 1)
                (+ i 1)
                (Cons t (Cons (substring start i s) acc))))
            ((None) (quote-go s b n close start (+ i 1) acc))))))))
