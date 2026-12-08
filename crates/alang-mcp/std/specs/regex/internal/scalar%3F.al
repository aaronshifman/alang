(namespace regex.internal)
(spec scalar? : (-> Int (! [] Bool)) (prop examples (fn () (list.all (fn (b) b) (Cons (not (scalar? -1)) (Cons (scalar? 0) (Cons (scalar? 55295) (Cons (not (scalar? 55296)) (Cons (not (scalar? 57343)) (Cons (scalar? 57344) (Cons (scalar? 1114111) (Cons (not (scalar? 1114112)) (Nil)))))))))))))
