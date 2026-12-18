(namespace http.internal)
(def framing : (-> Bool
                 Bool
                 Int
                 Int
                 (List (Pair String String))
                 (! [exn] (Result Frame HttpStep)))
  (fn (hd old mx code hs)
    (if (if hd
          true
          (if (eq code 101) true (if (eq code 204) true (eq code 304))))
      (Ok (Sized 0))
      (match (te-framing hs)
        ((Some te)
          (if old
            (Err (HttpBad "bad transfer-encoding"))
            (match te ((Ok fr) (Ok fr)) ((Err _) (Ok (UntilClose))))))
        ((None) (sized mx (fields hs "content-length")))))))
