(namespace json)
(spec json-int : (-> Json (! [] (Option Int))) (prop int (fn (k) (eq (json-int (JInt k)) (Some k)))) (prop not-a-float (fn (x) (eq (json-int (JFloat x)) (None)))) (prop other (fn (j) (match j ((JInt _) true) (_ (eq (json-int j) (None)))))))
