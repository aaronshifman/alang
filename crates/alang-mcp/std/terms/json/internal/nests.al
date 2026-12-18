(namespace json.internal)
(def nests : (-> (List (Pair (Result Json JsonError) (Option JsonError)))
               (! [] Bool))
  (fn (cases)
    (all
      (fn (p)
        (match p
          ((Pair r want)
            (eq (match r ((Ok _) (None)) ((Err e) (Some e))) want))))
      cases)))
