(namespace json.internal)
(def nest : (-> Json Json Json (! [] Json))
  (fn (a b c)
    (JObj
      (Cons
        (Pair "a"
          (JArr
            (Cons
              (JObj
                (Cons (Pair "b" a)
                  (Cons (Pair "c" (JArr (Cons b (Nil)))) (Nil))))
              (Cons (JArr (Cons (JArr (Cons c (Nil))) (Nil))) (Cons a (Nil))))))
        (Cons
          (Pair "d"
            (JObj
              (Cons (Pair "e" (JObj (Cons (Pair "f" b) (Nil))))
                (Cons (Pair "g" (JArr (Nil))) (Nil)))))
          (Cons (Pair "h" (JArr (Cons c (Cons (JArr (Cons b (Nil))) (Nil)))))
            (Nil)))))))
