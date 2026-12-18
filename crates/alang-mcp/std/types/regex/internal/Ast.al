(namespace regex.internal)
(data Ast
  (AEmpty)
  (AClass Bool (List (Pair Int Int)))
  (AAssert Int)
  (ACat (List Ast))
  (AAlt (List Ast))
  (ARep Int Int Bool Ast)
  (AGroup Int Ast))
