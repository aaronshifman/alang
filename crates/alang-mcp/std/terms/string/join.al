(namespace string)
(def join : (-> String (List String) (! [] String)) (fn (sep parts) (internal.concat (intersperse sep parts))))
