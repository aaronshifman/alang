(namespace random.internal)
(spec mix : (-> Int (! [exn] Int))
  (prop vectors
    (fn ()
      (eq
        (map mix
          (Cons 1
            (Cons -1
              (Cons -3523014627193176565
                (Cons 4611686018427387903
                  (Cons -4611686018427387904 (Cons 123456789 (Nil))))))))
        (Cons 2558316640067307269
          (Cons -2708867903416574275
            (Cons -3770609173976601753
              (Cons 3257252066719100766
                (Cons 1360429390938723525
                  (Cons 2678980445887905728 (Nil))))))))))
  (prop zero (fn () (eq (mix 0) 0))))
