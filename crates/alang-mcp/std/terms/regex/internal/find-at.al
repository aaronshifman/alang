(namespace regex.internal)
(def find-at : (-> Regex String Int (! [exn] (Option (List Int)))) (fn (re s start) (match re ((RegexOf _ g _ prog none) (search prog none (map (fn (_) -1) (range 0 (* 2 (+ g 1)))) s (string-length s) start (prev-scalar s start) (Run (Nil) none) (None))))))
