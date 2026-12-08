(namespace regex)
(def regex-find : (-> Regex String (! [exn] (Option Match))) (fn (re s) (match re ((RegexOf _ _ names _ _) (match (find-at re s 0) ((Some caps) (to-match s names caps)) ((None) (None)))))))
