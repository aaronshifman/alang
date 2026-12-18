(namespace regex.internal)
(def at : (-> String Int Int (! [exn] Int))
  (fn (s n i) (if (>= i n) -1 (char->int (string-char-at i s)))))
