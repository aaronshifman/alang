(namespace bytes)
(spec bytes-split-at : (-> Int Bytes (! [exn] (Pair Bytes Bytes)))
  (prop examples
    (fn ()
      (if (eq (bytes-split-at 1 #x"010203") (Pair #x"01" #x"0203"))
        (if (eq (bytes-split-at -1 #x"0102") (Pair #x"" #x"0102"))
          (eq (bytes-split-at 5 #x"0102") (Pair #x"0102" #x""))
          false)
        false)))
  (prop left-length
    (fn (b i)
      (match (bytes-split-at i b)
        ((Pair x _)
          (eq (bytes-length x)
            (if (< i 0) 0 (if (> i (bytes-length b)) (bytes-length b) i)))))))
  (prop rejoins
    (fn (b i)
      (match (bytes-split-at i b) ((Pair x y) (eq (bytes-append x y) b)))))
  (prop small
    (fn (b k)
      (let ((i (- (bit-and k 7) 2)))
        (match (bytes-split-at i b)
          ((Pair x _)
            (eq (bytes-length x)
              (if (< i 0)
                0
                (if (> i (bytes-length b)) (bytes-length b) i)))))))))
