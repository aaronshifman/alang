(namespace regex.internal)
(def nullable? : (-> Ast (! [] Bool)) (fn (a) (match a ((AEmpty) true) ((AClass _ _) false) ((AAssert _) true) ((ACat xs) (all-nullable? xs)) ((AAlt xs) (any-nullable? xs)) ((ARep lo _ _ x) (if (eq lo 0) true (nullable? x))) ((AGroup _ x) (nullable? x)))))
