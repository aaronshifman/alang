(namespace regex)
(def regex-split : (-> Regex String (! [exn] (List String)))
  (fn (re s)
    (match (fold
             (fn (acc m)
               (match acc
                 ((Pair at out)
                   (Pair (match-end m)
                     (Cons (substring at (match-start m) s) out)))))
             (Pair 0 (Nil))
             (regex-find-all re s))
      ((Pair at out) (reverse (Cons (substring at (string-length s) s) out))))))
