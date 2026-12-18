(namespace regex)
(def regex-source : (-> Regex (! [] String))
  (fn (re) (match re ((RegexOf src _ _ _ _ _) src))))
