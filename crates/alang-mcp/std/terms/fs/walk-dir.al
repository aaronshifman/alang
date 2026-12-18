(namespace fs)
(def walk-dir : (-> String
                  (! [Fs exn div] (Result (List String) (Pair String IoError))))
  (fn (dir)
    (match (walk dir (Nil)) ((Err e) (Err e)) ((Ok ps) (Ok (sort ps))))))
