(namespace fmt.internal)
(def decimal : (-> Float (! [exn] (Pair Bool (Pair (List Int) Int))))
  (fn (x)
    (let ((s (show x)))
      (let ((neg (starts-with "-" s)) (cs (chars s)))
        (match (cut #\e (if neg (drop 1 cs) cs))
          ((Pair m ex)
            (match (cut #\. m)
              ((Pair ip fp)
                (Pair neg
                  (Pair
                    (strip (map (fn (c) (- (char->int c) 48)) (append ip fp)))
                    (- (unwrap-or 0 (to-int (from-chars ex)))
                      (length fp))))))))))))
