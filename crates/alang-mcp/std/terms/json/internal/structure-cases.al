(namespace json.internal)
(def structure-cases : (-> Unit
                         (! [] (List (Pair String (Result Json JsonError)))))
  (fn ()
    (Cons
      (Pair " \t\n\r[ 1 ,\t2\n]\r\n"
        (Ok (JArr (Cons (JInt 1) (Cons (JInt 2) (Nil))))))
      (Cons
        (Pair "{\"a\":1,\"b\":2,\"a\":3}"
          (Ok
            (JObj
              (Cons (Pair "a" (JInt 1))
                (Cons (Pair "b" (JInt 2)) (Cons (Pair "a" (JInt 3)) (Nil)))))))
        (Cons
          (Pair "{ \"a\" : [ true , false , null ] ,\n\"\":{}}"
            (Ok
              (JObj
                (Cons
                  (Pair "a"
                    (JArr
                      (Cons (JBool true)
                        (Cons (JBool false) (Cons (JNull) (Nil))))))
                  (Cons (Pair "" (JObj (Nil))) (Nil))))))
          (Cons
            (Pair "[[],{},[[]],[{}]]"
              (Ok
                (JArr
                  (Cons (JArr (Nil))
                    (Cons (JObj (Nil))
                      (Cons (JArr (Cons (JArr (Nil)) (Nil)))
                        (Cons (JArr (Cons (JObj (Nil)) (Nil))) (Nil))))))))
            (Cons (Pair "true" (Ok (JBool true)))
              (Cons (Pair "false" (Ok (JBool false)))
                (Cons (Pair " null " (Ok (JNull)))
                  (Cons (Pair "[ ]" (Ok (JArr (Nil))))
                    (Cons (Pair "{ }" (Ok (JObj (Nil)))) (Nil))))))))))))
