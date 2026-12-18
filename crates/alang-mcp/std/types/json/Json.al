(namespace json)
(data Json
  (JNull)
  (JBool Bool)
  (JInt Int)
  (JFloat Float)
  (JStr String)
  (JArr (List Json))
  (JObj (List (Pair String Json))))
