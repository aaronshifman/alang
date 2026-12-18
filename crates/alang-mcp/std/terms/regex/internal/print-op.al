(namespace regex.internal)
(def print-op : (-> Int Int Bool (! [] String))
  (fn (lo hi greedy)
    (string-append
      (if (if (eq lo 0) (eq hi -1) false)
        "*"
        (if (if (eq lo 1) (eq hi -1) false)
          "+"
          (if (if (eq lo 0) (eq hi 1) false)
            "?"
            (if (eq hi -1)
              (string-append "{" (string-append (show lo) ",}"))
              (string-append "{"
                (string-append (show lo)
                  (if (eq lo hi)
                    "}"
                    (string-append "," (string-append (show hi) "}")))))))))
      (if greedy "" "?"))))
