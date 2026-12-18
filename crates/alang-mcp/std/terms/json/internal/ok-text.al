(namespace json.internal)
(def ok-text : (-> (Result String JsonError) (! [] String))
  (fn (r) (match r ((Ok t) t) ((Err _) ""))))
