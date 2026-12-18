(namespace regex)
(def regex-find : (-> Regex String (! [exn] (Option Match)))
  (fn (re s)
    (match re
      ((RegexOf _ _ names _ _ _)
        (match (find-at re s 0 false)
          ((Some caps) (to-match s names caps))
          ((None) (None)))))))
